// azro-parser — simpler than Python syntax: fn, optional let, null/true/false
use azro_ast::*;
use azro_diagnostics::{Location, ParseError, offset_to_location};
use azro_lexer::{Token, TokenKind, lex};

/// Type alias for the (args, kwargs) tuple returned by `parse_call_args`.
pub type CallArgs = (Vec<Expr>, Vec<(String, Expr)>);

/// The variables of an interpolated string whose name is a spelling that left
/// the language (card AZ-0049): the parts at an odd index are the variables.
fn interpolation_spelling(parts: &[String]) -> Option<&'static str> {
    const SPELLINGS: [&str; 5] = ["def", "True", "False", "none", "None"];
    parts.iter().skip(1).step_by(2).find_map(|part| {
        SPELLINGS
            .iter()
            .find(|spelling| **spelling == part.as_str())
            .copied()
    })
}

const MAX_PARSE_BLOCK_DEPTH: usize = 256;
const MAX_PARSE_RECURSION_DEPTH: usize = 256;
/// Stack the parser may use below its entry point on the caller's thread.
/// A program that needs more is parsed again on a thread whose stack size
/// is known (see `Parser::parse_module`).
const CALLER_STACK_BUDGET: usize = 192 * 1024;
/// Stack reserved for that thread. A debug build needs about 43 KiB per
/// expression level and about 9 KiB per block level, so 256 levels of each
/// stay below 13 MiB.
const PARSER_STACK_SIZE: usize = 32 * 1024 * 1024;
/// The part of it the parser may use before it reports the recursion limit;
/// the rest is a margin for frames that run between two nesting checks.
const PARSER_STACK_BUDGET: usize = PARSER_STACK_SIZE - 1024 * 1024;
/// The reason of the error E-VFY-DIR for a directive that is not the first node of its file.
const MISPLACED_DIRECTIVE: &str =
    "the directive is the first node of the file, before every statement";

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    src: String,
    loop_depth: usize,
    fn_depth: usize,
    block_depth: usize,
    recursion_depth: usize,
    /// Lowest stack address the parser may use; below it the recursion limit
    /// is reported. Zero disables the check.
    stack_floor: usize,
    stack_budget_hit: bool,
    /// The blocks under the explicit memory policy met so far, in source order.
    /// `parse_statements` moves them into the module.
    mem_explicit_blocks: Vec<MemExplicitBlock>,
}
impl Parser {
    pub fn new(mut tokens: Vec<Token>, src: &str) -> Self {
        if !matches!(tokens.last().map(|token| &token.kind), Some(TokenKind::Eof)) {
            tokens.push(Token::new(TokenKind::Eof, src.len(), src.len()));
        }
        Self {
            tokens,
            pos: 0,
            src: src.to_string(),
            loop_depth: 0,
            fn_depth: 0,
            block_depth: 0,
            recursion_depth: 0,
            stack_floor: 0,
            stack_budget_hit: false,
            mem_explicit_blocks: Vec::new(),
        }
    }
    fn peek(&self) -> &TokenKind {
        self.tokens
            .get(self.pos)
            .map(|t| &t.kind)
            .unwrap_or(&TokenKind::Eof)
    }
    /// The kind of the token `offset` tokens after the current one.
    fn peek_at(&self, offset: usize) -> &TokenKind {
        self.tokens
            .get(self.pos + offset)
            .map(|t| &t.kind)
            .unwrap_or(&TokenKind::Eof)
    }
    /// True when the current token is the name `word`.
    fn at_name(&self, word: &str) -> bool {
        matches!(self.peek(), TokenKind::Ident(name) if name == word)
    }
    fn peek_tok(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }
    fn advance(&mut self) -> &Token {
        let t = &self.tokens[self.pos.min(self.tokens.len() - 1)];
        if self.pos < self.tokens.len() {
            self.pos += 1;
        }
        t
    }
    fn loc(&self) -> Location {
        offset_to_location(&self.src, self.peek_tok().span.start)
    }
    fn span(&self) -> Span {
        self.peek_tok().span
    }

    /// The span of the last token consumed. It is the end of a construct
    /// (card AZ-0098): `span` gives the token that follows it, which is not
    /// part of it.
    fn last_span(&self) -> Span {
        self.tokens[self.pos.saturating_sub(1)].span
    }

    /// The span of a statement that ends with a block: from its first token to
    /// the end of the last statement of the block (card AZ-0098). A block
    /// without a statement ends at the last token consumed.
    fn span_of_block(&self, start: Span, body: &[Stmt]) -> Span {
        let end = match body.last() {
            Some(stmt) => stmt.span,
            None => self.last_span(),
        };
        start.merge(end)
    }

    /// Bound recursive expression productions so hostile source cannot
    /// exhaust the Rust call stack before the parser can report an error.
    /// The stack check also covers the frames that do not pass through here
    /// (binary operator levels, statement functions) by measuring the real
    /// stack use instead of counting frames.
    fn parse_nested<T>(
        &mut self,
        parser: fn(&mut Self) -> Result<T, ParseError>,
    ) -> Result<T, ParseError> {
        if self.recursion_depth >= MAX_PARSE_RECURSION_DEPTH || self.out_of_stack() {
            return Err(self.recursion_limit_exceeded());
        }
        self.recursion_depth += 1;
        let result = parser(self);
        self.recursion_depth -= 1;
        result
    }
    fn recursion_limit_exceeded(&self) -> ParseError {
        ParseError::ParserRecursionLimitExceeded {
            loc: self.loc(),
            limit: MAX_PARSE_RECURSION_DEPTH,
        }
    }
    /// True once the parser has used more stack than its budget allows.
    fn out_of_stack(&mut self) -> bool {
        if stack_pointer() < self.stack_floor {
            self.stack_budget_hit = true;
            true
        } else {
            false
        }
    }
    /// Depth of a tree that folds one chain step over a value of depth
    /// `left`. Chains are built by loops, so `parse_nested` does not see
    /// them; their depth is bounded here with the same limit.
    fn chain_depth(&self, left: usize, right: usize) -> Result<usize, ParseError> {
        let depth = 1 + left.max(right);
        if depth > MAX_PARSE_RECURSION_DEPTH {
            return Err(self.recursion_limit_exceeded());
        }
        Ok(depth)
    }
    fn eat(&mut self, k: &TokenKind) -> bool {
        if std::mem::discriminant(self.peek()) == std::mem::discriminant(k) {
            self.advance();
            true
        } else {
            false
        }
    }
    fn expect(&mut self, k: TokenKind, d: &str) -> Result<&Token, ParseError> {
        if matches!(self.peek(), TokenKind::Verify) {
            return Err(self.verify_directive_error(MISPLACED_DIRECTIVE));
        }
        if std::mem::discriminant(self.peek()) == std::mem::discriminant(&k) {
            Ok(self.advance())
        } else {
            Err(ParseError::Expected {
                loc: self.loc(),
                expected: d.to_string(),
                got: format!("{:?}", self.peek()),
            })
        }
    }
    fn skip_nl(&mut self) {
        while matches!(self.peek(), TokenKind::Newline) {
            self.advance();
        }
    }
    fn eat_nl(&mut self) {
        self.eat(&TokenKind::Newline);
    }

    pub fn parse_module(&mut self) -> Result<Module, ParseError> {
        self.stack_floor = stack_pointer().saturating_sub(CALLER_STACK_BUDGET);
        let result = self.parse_statements();
        if !self.stack_budget_hit {
            return result;
        }
        self.parse_module_on_parser_stack()
    }

    fn parse_statements(&mut self) -> Result<Module, ParseError> {
        let mut stmts = Vec::new();
        self.skip_nl();
        // The `@verify` directive is the first node of the file (decision D-02):
        // blank lines and comments may come before it, no statement may.
        let verify = if matches!(self.peek(), TokenKind::Verify) {
            Some(self.parse_verify_directive()?)
        } else {
            None
        };
        // The directive leaves the end of its line.
        self.skip_nl();
        while !matches!(self.peek(), TokenKind::Eof) {
            if matches!(self.peek(), TokenKind::Verify) {
                let reason = match &verify {
                    Some(first) => {
                        let at = offset_to_location(&self.src, first.span.start);
                        format!(
                            "a file carries at most one directive, and the first one is at {at}"
                        )
                    }
                    None => MISPLACED_DIRECTIVE.to_string(),
                };
                return Err(self.verify_directive_error(&reason));
            }
            if let Some(clause) = self.misplaced_contract_clause() {
                // Card AZ-0097: the top level of a file is not the body of a
                // function.
                return Err(self.contract_outside_function_error(clause));
            }
            if self.at_mem_explicit_block() {
                stmts.extend(self.parse_mem_explicit_block()?);
            } else {
                stmts.push(self.parse_stmt()?);
            }
            self.skip_nl();
        }
        let mut mem_explicit_blocks = std::mem::take(&mut self.mem_explicit_blocks);
        // In source order: a nested block is recorded before the block that
        // holds it, because it ends first.
        mem_explicit_blocks.sort_by_key(|block| block.span.start);
        Ok(Module {
            stmts,
            verify,
            mem_explicit_blocks,
        })
    }

    /// `@verify` and its list of profiles, up to the end of its line.
    fn parse_verify_directive(&mut self) -> Result<Spanned<VerifyDirective>, ParseError> {
        let start = self.span();
        self.advance();
        let mut profiles = vec![self.parse_verify_profile()?];
        // The short form `all` selects every profile: it is written alone, at
        // the first name of the list or at any later one.
        const ALL_ALONE: &str =
            "the end of the directive: `all` selects every profile and is written alone";
        while self.eat(&TokenKind::Comma) {
            if matches!(
                profiles.last().map(|profile| profile.node),
                Some(VerifyProfile::All)
            ) {
                return Err(ParseError::Expected {
                    loc: self.loc(),
                    expected: ALL_ALONE.to_string(),
                    got: format!("{:?}", self.peek()),
                });
            }
            let profile = self.parse_verify_profile()?;
            if profile.node == VerifyProfile::All {
                return Err(ParseError::Expected {
                    loc: offset_to_location(&self.src, profile.span.start),
                    expected: ALL_ALONE.to_string(),
                    got: format!("{:?}", TokenKind::Ident("all".to_string())),
                });
            }
            profiles.push(profile);
        }
        let end = profiles.last().map_or(start, |profile| profile.span);
        if !matches!(self.peek(), TokenKind::Newline | TokenKind::Eof) {
            return Err(ParseError::Expected {
                loc: self.loc(),
                expected: "the end of the directive (a line ending)".to_string(),
                got: format!("{:?}", self.peek()),
            });
        }
        Ok(Spanned::new(VerifyDirective { profiles }, start.merge(end)))
    }

    /// One name of the list of profiles of the directive.
    fn parse_verify_profile(&mut self) -> Result<Spanned<VerifyProfile>, ParseError> {
        let profile = match self.peek() {
            TokenKind::Ident(name) => match name.as_str() {
                "memory" => VerifyProfile::Memory,
                "init" => VerifyProfile::Init,
                "bounds" => VerifyProfile::Bounds,
                "int" => VerifyProfile::Int,
                "contracts" => VerifyProfile::Contracts,
                "unsafe" => VerifyProfile::Unsafe,
                "all" => VerifyProfile::All,
                _ => return Err(self.unknown_profile()),
            },
            _ => return Err(self.unknown_profile()),
        };
        let span = self.span();
        self.advance();
        Ok(Spanned::new(profile, span))
    }

    fn unknown_profile(&self) -> ParseError {
        ParseError::Expected {
            loc: self.loc(),
            expected: "a profile of `@verify`: `memory`, `init`, `bounds`, `int`, `contracts`, `unsafe` or `all`"
                .to_string(),
            got: format!("{:?}", self.peek()),
        }
    }

    /// The error E-VFY-DIR at the current token, which is a `@verify` token.
    fn verify_directive_error(&self, reason: &str) -> ParseError {
        ParseError::VerifyDirective {
            loc: self.loc(),
            reason: reason.to_string(),
        }
    }

    /// Parses the module again on a thread whose stack size is known. The
    /// first attempt stopped because the caller's stack budget ran out, so
    /// the parser state is reset before the second pass.
    fn parse_module_on_parser_stack(&mut self) -> Result<Module, ParseError> {
        let limit_error = self.recursion_limit_exceeded();
        self.pos = 0;
        self.loop_depth = 0;
        self.fn_depth = 0;
        self.block_depth = 0;
        self.recursion_depth = 0;
        self.stack_budget_hit = false;
        self.mem_explicit_blocks.clear();
        std::thread::scope(|scope| -> Result<Module, ParseError> {
            let handle = std::thread::Builder::new()
                .stack_size(PARSER_STACK_SIZE)
                .spawn_scoped(scope, || {
                    self.stack_floor = stack_pointer().saturating_sub(PARSER_STACK_BUDGET);
                    self.parse_statements()
                })
                .map_err(|_| limit_error)?;
            match handle.join() {
                Ok(result) => result,
                Err(payload) => std::panic::resume_unwind(payload),
            }
        })
    }

    fn parse_stmt(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        match self.peek().clone() {
            TokenKind::Let => self.parse_let_or_destruct(),
            // An owner of the explicit domain: `own name = alloc T(v)` or
            // `own name`. `own` is a name everywhere else (`own = 1` stays
            // an assignment to a local of that name).
            TokenKind::Ident(word)
                if word == "own" && matches!(self.peek_at(1), TokenKind::Ident(_)) =>
            {
                self.parse_own()
            }
            TokenKind::Def | TokenKind::Async => self.parse_fn(),
            TokenKind::Class => self.parse_class(),
            TokenKind::If => self.parse_if(),
            TokenKind::Unless => self.parse_unless(),
            TokenKind::While => self.parse_while(),
            TokenKind::Until => self.parse_until(),
            TokenKind::For => self.parse_for(),
            TokenKind::Repeat => self.parse_repeat(),
            TokenKind::Match => self.parse_match(),
            TokenKind::Break => {
                if self.loop_depth == 0 {
                    return Err(ParseError::BreakOutsideLoop { loc: self.loc() });
                }
                let s = self.span();
                self.advance();
                self.eat_nl();
                Ok(Spanned::new(StmtKind::Break, s))
            }
            TokenKind::Continue => {
                if self.loop_depth == 0 {
                    return Err(ParseError::ContinueOutsideLoop { loc: self.loc() });
                }
                let s = self.span();
                self.advance();
                self.eat_nl();
                Ok(Spanned::new(StmtKind::Continue, s))
            }
            TokenKind::Pass => {
                let s = self.span();
                self.advance();
                self.eat_nl();
                Ok(Spanned::new(StmtKind::Pass, s))
            }
            TokenKind::Return => self.parse_return(),
            TokenKind::Try => self.parse_try(),
            TokenKind::Raise => {
                self.advance();
                let e = self.parse_expr()?;
                let end = e.span;
                self.eat_nl();
                Ok(Spanned::new(StmtKind::Raise(e), start.merge(end)))
            }
            TokenKind::Import => self.parse_import(),
            TokenKind::From => self.parse_from_import(),
            // `?` shorthand: `? expr` desugars to `print(expr)`
            TokenKind::Question => self.parse_print_shorthand(),
            // `export name` — marks a binding as exported from the module
            TokenKind::Export => self.parse_export(),
            // The `@verify` directive is admitted at the head of the file only.
            TokenKind::Verify => Err(self.verify_directive_error(MISPLACED_DIRECTIVE)),
            _ => {
                let expr = self.parse_expr()?;
                self.parse_assign_or_expr(expr, start)
            }
        }
    }

    /// `export name` — marks an existing binding as exported.
    /// The binding must already exist in the module scope.
    fn parse_export(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance(); // consume `export`
        let name = self.expect_ident()?;
        let end = self.last_span();
        self.eat_nl();
        Ok(Spanned::new(StmtKind::Export { name }, start.merge(end)))
    }

    /// Parse `let` — either a simple `let name = expr` or a destructuring
    /// `let [a, b, c] = list` or `let {k1, k2} = dict`.
    fn parse_let_or_destruct(&mut self) -> Result<Stmt, ParseError> {
        // Peek ahead: if the token after `let` is `[` or `{`, it's destructuring.
        let start = self.span();
        self.advance(); // consume `let`
        match self.peek().clone() {
            TokenKind::LBracket => {
                // List destructuring: let [a, b, c] = expr
                self.advance(); // consume [
                let mut names = Vec::new();
                let mut rest = None;
                while !matches!(self.peek(), TokenKind::RBracket | TokenKind::Eof) {
                    if matches!(self.peek(), TokenKind::Star)
                        || (matches!(self.peek(), TokenKind::Ident(_)) && false)
                    {
                        // ...rest syntax not yet supported; treat `*name` as rest
                        self.advance();
                        rest = Some(self.expect_ident()?);
                        break;
                    }
                    names.push(self.expect_ident()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(TokenKind::RBracket, "`]`")?;
                self.expect(TokenKind::Assign, "`=`")?;
                let value = self.parse_expr()?;
                let end = value.span;
                self.eat_nl();
                Ok(Spanned::new(
                    StmtKind::LetDestruct {
                        pattern: DestructPattern::List { names, rest },
                        value,
                    },
                    start.merge(end),
                ))
            }
            TokenKind::LBrace => {
                // Dict destructuring: let {k1, k2: alias} = expr
                self.advance(); // consume {
                let mut entries = Vec::new();
                let rest = None;
                while !matches!(self.peek(), TokenKind::RBrace | TokenKind::Eof) {
                    let key = self.expect_ident()?;
                    let alias = if self.eat(&TokenKind::Colon) {
                        self.expect_ident()?
                    } else {
                        key.clone()
                    };
                    entries.push((key, alias));
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(TokenKind::RBrace, "`}`")?;
                self.expect(TokenKind::Assign, "`=`")?;
                let value = self.parse_expr()?;
                let end = value.span;
                self.eat_nl();
                Ok(Spanned::new(
                    StmtKind::LetDestruct {
                        pattern: DestructPattern::Dict { entries, rest },
                        value,
                    },
                    start.merge(end),
                ))
            }
            _ => {
                // Regular let: let name [: type] = expr
                let name = self.expect_ident()?;
                let ty = if self.eat(&TokenKind::Colon) {
                    Some(self.parse_type()?)
                } else {
                    None
                };
                self.expect(TokenKind::Assign, "`=`")?;
                let val = self.parse_expr()?;
                let end = val.span;
                self.eat_nl();
                Ok(Spanned::new(
                    StmtKind::Let {
                        name,
                        ty,
                        value: val,
                    },
                    start.merge(end),
                ))
            }
        }
    }

    /// An owner of the explicit memory domain (decision D-01; AZ-0145,
    /// slice 1): `own name = alloc T(value) [align A]` declares and
    /// initializes it, `own name [: T]` declares it alone. The parser is not
    /// told the memory policy of the function: the translation refuses the
    /// forms outside a `mem explicit` function by name.
    fn parse_own(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance(); // consume `own`
        let name = self.expect_ident()?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type()?)
        } else {
            None
        };
        if !self.eat(&TokenKind::Assign) {
            let end = self.last_span();
            self.eat_nl();
            return Ok(Spanned::new(
                StmtKind::OwnDecl { name, ty },
                start.merge(end),
            ));
        }
        if !self.at_alloc() {
            return Err(ParseError::Expected {
                loc: self.loc(),
                expected: format!("`alloc T({name})`, the only initializer of the owner `{name}`"),
                got: format!("{:?}", self.peek()),
            });
        }
        let init = self.parse_alloc()?;
        let ExprKind::Alloc {
            ty: init_ty,
            value,
            align,
        } = init.node
        else {
            unreachable!("`at_alloc` was checked");
        };
        if let Some(written) = ty
            && written != init_ty
        {
            return Err(ParseError::Expected {
                loc: self.loc(),
                expected: format!(
                    "the element type `{}` of the allocation, which the owner `{name}` declares",
                    type_text(&init_ty)
                ),
                got: format!("`{}`", type_text(&written)),
            });
        }
        let end = init.span;
        self.eat_nl();
        Ok(Spanned::new(
            StmtKind::OwnAlloc {
                name,
                ty: init_ty,
                value: *value,
                align,
            },
            start.merge(end),
        ))
    }

    /// True when an allocation starts at the current token: the name `alloc`
    /// followed by a type name and a parenthesis, `alloc T(v)`. A call of a
    /// function named `alloc` (`alloc(v)`) stays a call.
    fn at_alloc(&self) -> bool {
        self.at_name("alloc")
            && matches!(self.peek_at(1), TokenKind::Ident(_))
            && matches!(self.peek_at(2), TokenKind::LParen)
    }

    /// `alloc T(value) [align A]`: the allocation of the explicit domain. The
    /// alignment is a positive integer literal; the translation decides which
    /// ones it admits.
    fn parse_alloc(&mut self) -> Result<Expr, ParseError> {
        let start = self.span();
        self.advance(); // consume `alloc`
        let ty = self.parse_type()?;
        self.expect(TokenKind::LParen, "`(`")?;
        let value = self.parse_expr()?;
        self.expect(TokenKind::RParen, "`)`")?;
        let mut end = self.last_span();
        let align = if self.at_name("align") {
            self.advance();
            let TokenKind::Int(number) = self.peek().clone() else {
                return Err(ParseError::Expected {
                    loc: self.loc(),
                    expected: "a positive integer literal after `align`".to_owned(),
                    got: format!("{:?}", self.peek()),
                });
            };
            self.advance();
            end = self.last_span();
            match u32::try_from(number).ok().filter(|align| *align > 0) {
                Some(align) => Some(align),
                None => {
                    return Err(ParseError::Expected {
                        loc: offset_to_location(&self.src, end.start),
                        expected: "an alignment between 1 and 4294967295".to_owned(),
                        got: format!("{number}"),
                    });
                }
            }
        } else {
            None
        };
        Ok(Spanned::new(
            ExprKind::Alloc {
                ty,
                value: Box::new(value),
                align,
            },
            start.merge(end),
        ))
    }

    /// `? expr` desugars to `print(expr)` — a concise print shorthand.
    /// Works with any expression: `? "hi"`, `? $"$x"`, `? x + 1`, `? greet("a")`
    fn parse_print_shorthand(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance(); // consume ?
        let expr = self.parse_expr()?;
        let end = expr.span;
        // Build: print(expr) as a Call expression statement
        let print_name = Spanned::new(ExprKind::Name("print".into()), start);
        let call = Spanned::new(
            ExprKind::Call {
                callee: Box::new(print_name),
                args: vec![expr],
                kwargs: vec![],
            },
            start.merge(end),
        );
        self.eat_nl();
        Ok(Spanned::new(StmtKind::Expr(call), start.merge(end)))
    }

    /// Eat an optional `:` token. Returns true if a colon was present.
    /// Azro allows blocks to be introduced by either `:`+newline OR a bare
    /// newline+indent (Python requires the colon; Azro makes it optional).
    fn eat_optional_colon(&mut self) {
        let _ = self.eat(&TokenKind::Colon);
    }

    /// True at the end of the line, of the file or of the block (the
    /// decisions (525) and (535)): the lexer emits a `Dedent` before `Eof`
    /// when a file ends inside a block, so a line that ends a file without
    /// its final newline is closed by a `Dedent`, not by a line ending.
    fn at_end_of_line(&self) -> bool {
        matches!(
            self.peek(),
            TokenKind::Newline | TokenKind::Eof | TokenKind::Dedent
        )
    }

    /// `return`, bare or with its values: `return a, b` is `return (a, b)`
    /// (the decision (519)); the value is read by [`Parser::returned_value`].
    /// A bare `return` ends where its list ends, at the end of the line, of
    /// the file or of the block (the decision (525),
    /// [`Parser::at_end_of_line`]).
    fn parse_return(&mut self) -> Result<Stmt, ParseError> {
        if self.fn_depth == 0 {
            return Err(ParseError::ReturnOutsideFunction { loc: self.loc() });
        }
        let start = self.span();
        self.advance();
        let val = if self.at_end_of_line() {
            None
        } else {
            Some(self.returned_value()?)
        };
        let end = val.as_ref().map(|e| e.span).unwrap_or(start);
        self.eat_nl();
        Ok(Spanned::new(StmtKind::Return(val), start.merge(end)))
    }

    /// The value of a `return` that carries one. A comma after a value starts
    /// the list of a tuple, built as the parentheses build it (the decision
    /// (519)): a comma alone after one value makes a tuple of one value
    /// (`return a,` is `return (a,)`), a comma after the last value stays as
    /// it does between the parentheses (`return a, b,` is `return (a, b,)`),
    /// a tuple between the commas stays nested, and the list ends the line.
    /// Without a comma the value is the expression it is. A comma with no
    /// value before it, or written right after another comma, is refused by
    /// name at the comma.
    fn returned_value(&mut self) -> Result<Expr, ParseError> {
        const NO_VALUE_BEFORE: &str =
            "a value before the comma after `return` (`return a, b` returns `(a, b)`)";
        const NO_VALUE_BETWEEN: &str =
            "a value between two commas after `return` (`return a, b` returns `(a, b)`)";
        // The refusal at the comma under the cursor.
        let comma_without_value = |parser: &Self, expected: &str| ParseError::Expected {
            loc: parser.loc(),
            expected: expected.to_owned(),
            got: format!("{:?}", parser.peek()),
        };
        if matches!(self.peek(), TokenKind::Comma) {
            return Err(comma_without_value(self, NO_VALUE_BEFORE));
        }
        let first = self.parse_expr()?;
        if !self.eat(&TokenKind::Comma) {
            return Ok(first);
        }
        let start = first.span;
        let mut items = vec![first];
        // The end of the line, of the file or of the block ends the list: the
        // last comma eaten is then a trailing one.
        while !self.at_end_of_line() {
            if matches!(self.peek(), TokenKind::Comma) {
                return Err(comma_without_value(self, NO_VALUE_BETWEEN));
            }
            items.push(self.parse_expr()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.last_span();
        Ok(Spanned::new(ExprKind::Tuple(items), start.merge(end)))
    }

    fn parse_if(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance();
        let cond = self.parse_expr()?;
        self.eat_optional_colon();
        self.eat_nl();
        let then = self.parse_block()?;
        let mut elifs = Vec::new();
        let mut els = None;
        loop {
            self.skip_nl();
            if matches!(self.peek(), TokenKind::Elif) {
                self.advance();
                let c = self.parse_expr()?;
                self.eat_optional_colon();
                self.eat_nl();
                let b = self.parse_block()?;
                elifs.push((c, b));
            } else if matches!(self.peek(), TokenKind::Else) {
                self.advance();
                self.eat_optional_colon();
                self.eat_nl();
                els = Some(self.parse_block()?);
                break;
            } else {
                break;
            }
        }
        let span = self.span_of_block(
            start,
            els.as_deref()
                .or_else(|| elifs.last().map(|(_, body)| body.as_slice()))
                .unwrap_or(&then),
        );
        Ok(Spanned::new(
            StmtKind::If {
                condition: cond,
                then_body: then,
                elif_clauses: elifs,
                else_body: els,
            },
            span,
        ))
    }

    fn parse_while(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance();
        let cond = self.parse_expr()?;
        self.eat_optional_colon();
        self.eat_nl();
        self.loop_depth += 1;
        let body = self.parse_block()?;
        self.loop_depth -= 1;
        let span = self.span_of_block(start, &body);
        Ok(Spanned::new(
            StmtKind::While {
                condition: cond,
                body,
            },
            span,
        ))
    }

    fn parse_until(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance();
        let cond = self.parse_expr()?;
        self.eat_optional_colon();
        self.eat_nl();
        self.loop_depth += 1;
        let body = self.parse_block()?;
        self.loop_depth -= 1;
        let span = self.span_of_block(start, &body);
        Ok(Spanned::new(
            StmtKind::Until {
                condition: cond,
                body,
            },
            span,
        ))
    }

    fn parse_unless(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance();
        let cond = self.parse_expr()?;
        self.eat_optional_colon();
        self.eat_nl();
        let body = self.parse_block()?;
        let else_body = if matches!(self.peek(), TokenKind::Else) {
            self.advance();
            self.eat_optional_colon();
            self.eat_nl();
            Some(self.parse_block()?)
        } else {
            None
        };
        let span = self.span_of_block(start, else_body.as_deref().unwrap_or(&body));
        Ok(Spanned::new(
            StmtKind::Unless {
                condition: cond,
                body,
                else_body,
            },
            span,
        ))
    }

    fn parse_repeat(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance();
        let count = self.parse_expr()?;
        self.eat_optional_colon();
        self.eat_nl();
        self.loop_depth += 1;
        let body = self.parse_block()?;
        self.loop_depth -= 1;
        let span = self.span_of_block(start, &body);
        Ok(Spanned::new(StmtKind::Repeat { count, body }, span))
    }

    fn parse_match(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance();
        let expr = self.parse_expr()?;
        self.eat_optional_colon();
        self.eat_nl();
        self.expect(TokenKind::Indent, "indented match body")?;
        let mut arms = Vec::new();
        let mut else_body = None;
        loop {
            self.skip_nl();
            if matches!(self.peek(), TokenKind::Dedent | TokenKind::Eof) {
                break;
            }
            if matches!(self.peek(), TokenKind::Else) {
                self.advance();
                self.eat_optional_colon();
                self.eat_nl();
                else_body = Some(self.parse_block()?);
                break;
            }
            // The head of an arm is its pattern, read at the level below the
            // conditional expression so that `if` after a pattern starts its
            // guard (AZ-0217); a bare conditional expression there is a
            // parse error.
            let pattern = self.parse_pipeline()?;
            let guard = if matches!(self.peek(), TokenKind::If) {
                self.advance();
                Some(self.parse_pipeline()?)
            } else {
                None
            };
            self.eat_optional_colon();
            self.eat_nl();
            let body = self.parse_block()?;
            arms.push(MatchArm {
                pattern,
                guard,
                body,
            });
        }
        self.eat(&TokenKind::Dedent);
        let span = self.span_of_block(
            start,
            else_body
                .as_deref()
                .or_else(|| arms.last().map(|arm| arm.body.as_slice()))
                .unwrap_or(&[]),
        );
        Ok(Spanned::new(
            StmtKind::Match {
                expr,
                arms,
                else_body,
            },
            span,
        ))
    }

    fn parse_for(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance();
        let name = self.expect_ident()?;
        self.expect(TokenKind::In, "`in`")?;
        let iter = self.parse_expr()?;
        self.eat_optional_colon();
        self.eat_nl();
        self.loop_depth += 1;
        let body = self.parse_block()?;
        self.loop_depth -= 1;
        let span = self.span_of_block(start, &body);
        Ok(Spanned::new(StmtKind::For { name, iter, body }, span))
    }

    fn parse_fn(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        let is_async = if matches!(self.peek(), TokenKind::Async) {
            self.advance();
            true
        } else {
            false
        };
        if let TokenKind::Removed(spelling) = self.peek().clone() {
            return Err(self.removed_spelling_error(spelling));
        }
        self.expect(TokenKind::Def, "`fn`")?;
        let name = self.expect_ident()?;

        // The parameters are written between parentheses, also for a function
        // without parameter (card AZ-0049): `fn name a, b` and `fn name` left
        // the language.
        if !matches!(self.peek(), TokenKind::LParen) {
            let loc = self.loc();
            let message = self.message_header_without_parens(&name);
            return Err(ParseError::InvalidFunctionParameters { loc, message });
        }
        self.advance();
        let params = self.parse_params()?;
        self.expect(TokenKind::RParen, "`)`")?;

        self.validate_params(&params)?;
        // The memory policy of the whole function (decision D-01) is written
        // `mem explicit`, before or after the return type, once.
        let mem_before = self.eat_mem_explicit();
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        let mem_after = self.eat_mem_explicit();
        let mem_explicit = match (mem_before, mem_after) {
            (Some(span), None) | (None, Some(span)) => Some(span),
            (Some(_), Some(second)) => {
                return Err(ParseError::Expected {
                    loc: offset_to_location(&self.src, second.start),
                    expected: "the body of the function (`mem explicit` is written once)"
                        .to_string(),
                    got: format!("{:?}", TokenKind::Ident("mem".to_string())),
                });
            }
            (None, None) => None,
        };
        self.eat_optional_colon();
        self.eat_nl();
        let saved_loop_depth = std::mem::replace(&mut self.loop_depth, 0);
        self.fn_depth += 1;
        let mut contracts = Vec::new();
        let body_result = self.parse_block_with_contracts(Some(&mut contracts));
        self.fn_depth -= 1;
        self.loop_depth = saved_loop_depth;
        let mut body = body_result?;

        // Implicit return: if the last statement is a bare expression and
        // there's no explicit `return` in the body, append a Return statement
        // that returns the last expression's value.
        apply_implicit_return(&mut body);

        let span = self.span_of_block(start, &body);
        Ok(Spanned::new(
            StmtKind::FnDef(FnDef {
                name,
                params,
                return_ty: ret,
                body,
                is_async,
                mem_explicit,
                contracts,
            }),
            span,
        ))
    }

    /// True when the current token is the name `mem` followed by the name
    /// `explicit`: the two words of the modifier of a function, where nothing
    /// else can follow the parameter list.
    fn at_mem_explicit(&self) -> bool {
        self.at_name("mem")
            && matches!(self.peek_at(1), TokenKind::Ident(word) if word == "explicit")
    }

    /// True when a block under the explicit memory policy starts at the
    /// current token: `mem explicit`, an optional colon, the end of the line
    /// and an indented block. Without that block, `mem` and `explicit` are two
    /// names written one after the other, as before the construct.
    fn at_mem_explicit_block(&self) -> bool {
        if !self.at_mem_explicit() {
            return false;
        }
        let mut offset = 2;
        if matches!(self.peek_at(offset), TokenKind::Colon) {
            offset += 1;
        }
        if !matches!(self.peek_at(offset), TokenKind::Newline) {
            return false;
        }
        while matches!(self.peek_at(offset), TokenKind::Newline) {
            offset += 1;
        }
        matches!(self.peek_at(offset), TokenKind::Indent)
    }

    /// Eats the modifier `mem explicit` of a function and gives its span.
    fn eat_mem_explicit(&mut self) -> Option<Span> {
        if !self.at_mem_explicit() {
            return None;
        }
        let start = self.span();
        self.advance();
        let end = self.span();
        self.advance();
        Some(start.merge(end))
    }

    /// A block under the explicit memory policy: `mem explicit`, an optional
    /// colon and an indented block. The statements of the block are returned
    /// to the list that contains the construct, in order; the block itself is
    /// recorded with its spans (see `Module::mem_explicit_blocks`).
    fn parse_mem_explicit_block(&mut self) -> Result<Vec<Stmt>, ParseError> {
        let keyword = self
            .eat_mem_explicit()
            .expect("the caller checked for `mem explicit`");
        self.eat_optional_colon();
        self.skip_nl();
        let body = self.parse_block()?;
        let end = body.last().map_or(keyword.end, |stmt| stmt.span.end);
        self.mem_explicit_blocks.push(MemExplicitBlock {
            keyword,
            span: Span::new(keyword.start, end),
        });
        Ok(body)
    }

    /// The clause written on the line that starts at the current token when
    /// that line cannot be an expression statement, for a statement list that
    /// is not the body of a function: the clause is then written outside every
    /// function (card AZ-0097). `requires(x)`, `requires[0]` and `requires - 1`
    /// stay the expressions they are outside a function. The result names the
    /// clause.
    fn misplaced_contract_clause(&self) -> Option<&'static str> {
        match (self.peek(), self.peek_at(1), self.peek_at(2)) {
            (TokenKind::Ident(word), next, _)
                if (word == "requires" || word == "ensures")
                    && starts_expression_after_a_name(next) =>
            {
                Some(if word == "requires" {
                    "requires"
                } else {
                    "ensures"
                })
            }
            (TokenKind::Ident(word), TokenKind::Ident(contract), TokenKind::LParen)
                if word == "unsafe" && contract == "contract" =>
            {
                Some("unsafe contract")
            }
            _ => None,
        }
    }

    /// The error E-VFY-CLAUSE for the clause that starts at the current token.
    fn contract_outside_function_error(&self, clause: &str) -> ParseError {
        ParseError::ContractOutsideFunction {
            loc: self.loc(),
            clause: clause.to_string(),
        }
    }

    /// The clause written on the line that starts at the current token, when
    /// there is one: `requires` and `ensures` are clauses when any expression
    /// of the language follows them (card AZ-0097), and `unsafe contract` is a
    /// clause when `(` follows the two words. Only the body of a function
    /// asks (`parse_block_inner`).
    fn peek_contract_clause(&self) -> Option<ContractKind> {
        match (self.peek(), self.peek_at(1), self.peek_at(2)) {
            (TokenKind::Ident(word), next, _) if word == "requires" || word == "ensures" => {
                starts_clause_expression(next).then_some(if word == "requires" {
                    ContractKind::Requires
                } else {
                    ContractKind::Ensures
                })
            }
            (TokenKind::Ident(word), TokenKind::Ident(contract), TokenKind::LParen)
                if word == "unsafe" && contract == "contract" =>
            {
                Some(ContractKind::UnsafeContract)
            }
            _ => None,
        }
    }

    /// One contract clause, up to the end of its line; that end may be the
    /// one of the file or of the block (the decision (535)): one clause is
    /// written on one line, and a token that follows it on that line is
    /// refused.
    fn parse_contract_clause(&mut self, kind: ContractKind) -> Result<ContractClause, ParseError> {
        let start = self.span();
        let expr = match kind {
            ContractKind::Requires | ContractKind::Ensures => {
                self.advance();
                self.parse_expr()?
            }
            ContractKind::UnsafeContract => {
                self.advance();
                let contract = self.span();
                self.advance();
                self.expect(TokenKind::LParen, "`(` after `unsafe contract`")?;
                let (args, kwargs) = self.parse_call_args()?;
                let end = self.expect(TokenKind::RParen, "`)`")?.span;
                Spanned::new(
                    ExprKind::Call {
                        callee: Box::new(Spanned::new(
                            ExprKind::Name("contract".to_string()),
                            contract,
                        )),
                        args,
                        kwargs,
                    },
                    contract.merge(end),
                )
            }
        };
        let end = expr.span;
        if !self.at_end_of_line() {
            return Err(ParseError::Expected {
                loc: self.loc(),
                expected: "the end of the clause: one clause is written on one line".to_string(),
                got: format!("{:?}", self.peek()),
            });
        }
        Ok(ContractClause {
            kind,
            span: start.merge(end),
            expr,
        })
    }

    fn parse_class(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance();
        let name = self.expect_ident()?;
        let base = if self.eat(&TokenKind::LParen) {
            let b = self.expect_ident()?;
            self.expect(TokenKind::RParen, "`)`")?;
            Some(b)
        } else {
            None
        };
        self.eat_optional_colon();
        self.eat_nl();
        let saved_loop_depth = std::mem::replace(&mut self.loop_depth, 0);
        let body_result = self.parse_block();
        self.loop_depth = saved_loop_depth;
        let body = body_result?;
        let span = self.span_of_block(start, &body);
        Ok(Spanned::new(
            StmtKind::ClassDef(ClassDef { name, base, body }),
            span,
        ))
    }

    fn parse_try(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance();
        self.eat_optional_colon();
        self.eat_nl();
        let body = self.parse_block()?;
        let mut catch_c = None;
        let mut fin = None;
        loop {
            self.skip_nl();
            if matches!(self.peek(), TokenKind::Catch) {
                self.advance();
                let ev = if matches!(self.peek(), TokenKind::Colon | TokenKind::Newline) {
                    None
                } else {
                    Some(self.expect_ident()?)
                };
                self.eat_optional_colon();
                self.eat_nl();
                let cb = self.parse_block()?;
                catch_c = Some(TryCatch {
                    err_var: ev,
                    body: cb,
                });
            } else if matches!(self.peek(), TokenKind::Finally) {
                self.advance();
                self.eat_optional_colon();
                self.eat_nl();
                fin = Some(self.parse_block()?);
            } else {
                break;
            }
        }
        let span = self.span_of_block(
            start,
            fin.as_deref()
                .or_else(|| catch_c.as_ref().map(|clause| clause.body.as_slice()))
                .unwrap_or(&body),
        );
        Ok(Spanned::new(
            StmtKind::Try {
                body,
                catch_clause: catch_c,
                finally_body: fin,
            },
            span,
        ))
    }

    fn parse_import(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance();
        let path = self.parse_dotted()?;
        let alias = if self.eat(&TokenKind::As) {
            Some(self.expect_ident()?)
        } else {
            None
        };
        let end = self.last_span();
        self.eat_nl();
        Ok(Spanned::new(
            StmtKind::Import { path, alias },
            start.merge(end),
        ))
    }
    fn parse_from_import(&mut self) -> Result<Stmt, ParseError> {
        let start = self.span();
        self.advance();
        let path = self.parse_dotted()?;
        self.expect(TokenKind::Import, "`import`")?;
        let name = self.expect_ident()?;
        let alias = if self.eat(&TokenKind::As) {
            Some(self.expect_ident()?)
        } else {
            None
        };
        let end = self.last_span();
        self.eat_nl();
        Ok(Spanned::new(
            StmtKind::FromImport { path, name, alias },
            start.merge(end),
        ))
    }
    fn parse_dotted(&mut self) -> Result<Vec<String>, ParseError> {
        let mut p = vec![self.expect_ident()?];
        while self.eat(&TokenKind::Dot) {
            p.push(self.expect_ident()?);
        }
        Ok(p)
    }

    fn parse_assign_or_expr(&mut self, expr: Expr, start: Span) -> Result<Stmt, ParseError> {
        let aug = match self.peek() {
            TokenKind::PlusEq => Some(BinOp::Add),
            TokenKind::MinusEq => Some(BinOp::Sub),
            TokenKind::StarEq => Some(BinOp::Mul),
            TokenKind::SlashEq => Some(BinOp::Div),
            TokenKind::PercentEq => Some(BinOp::Mod),
            _ => None,
        };
        if let Some(op) = aug {
            self.advance();
            let name = match &expr.node {
                ExprKind::Name(n) => n.clone(),
                _ => return Err(ParseError::InvalidAssignTarget { loc: self.loc() }),
            };
            let val = self.parse_expr()?;
            let end = val.span;
            self.eat_nl();
            return Ok(Spanned::new(
                StmtKind::AugAssign {
                    target: name,
                    op,
                    value: val,
                },
                start.merge(end),
            ));
        }
        if matches!(self.peek(), TokenKind::Assign) {
            self.advance();
            // Check for destructuring: `[a, b] = expr` or `{k: v} = expr`
            if let ExprKind::List(items) = &expr.node {
                // List destructuring without `let`
                let mut names = Vec::new();
                let rest = None;
                for item in items {
                    if let ExprKind::Name(n) = &item.node {
                        names.push(n.clone());
                    } else {
                        return Err(ParseError::InvalidAssignTarget { loc: self.loc() });
                    }
                }
                let val = self.parse_expr()?;
                let end = val.span;
                self.eat_nl();
                return Ok(Spanned::new(
                    StmtKind::LetDestruct {
                        pattern: DestructPattern::List { names, rest },
                        value: val,
                    },
                    start.merge(end),
                ));
            }
            if let ExprKind::Dict(pairs) = &expr.node {
                // Dict destructuring without `let`
                let mut entries = Vec::new();
                let rest = None;
                for (k, v) in pairs {
                    let key = match &k.node {
                        ExprKind::Str(s) => s.clone(),
                        ExprKind::Name(n) => n.clone(),
                        _ => return Err(ParseError::InvalidAssignTarget { loc: self.loc() }),
                    };
                    let alias = match &v.node {
                        ExprKind::Name(n) => n.clone(),
                        _ => return Err(ParseError::InvalidAssignTarget { loc: self.loc() }),
                    };
                    entries.push((key, alias));
                }
                let val = self.parse_expr()?;
                let end = val.span;
                self.eat_nl();
                return Ok(Spanned::new(
                    StmtKind::LetDestruct {
                        pattern: DestructPattern::Dict { entries, rest },
                        value: val,
                    },
                    start.merge(end),
                ));
            }
            let target = expr_to_target(expr)
                .ok_or_else(|| ParseError::InvalidAssignTarget { loc: self.loc() })?;
            let val = self.parse_expr()?;
            let end = val.span;
            self.eat_nl();
            return Ok(Spanned::new(
                StmtKind::Assign { target, value: val },
                start.merge(end),
            ));
        }
        let end = expr.span;
        self.eat_nl();
        Ok(Spanned::new(StmtKind::Expr(expr), start.merge(end)))
    }

    fn parse_block(&mut self) -> Result<Vec<Stmt>, ParseError> {
        self.parse_block_with_contracts(None)
    }

    /// An indented block. With `contracts`, a contract clause written on a
    /// line of the block is added to it instead of the statements: the body of
    /// a function is such a block. A block needs one statement.
    fn parse_block_with_contracts(
        &mut self,
        contracts: Option<&mut Vec<ContractClause>>,
    ) -> Result<Vec<Stmt>, ParseError> {
        if self.block_depth >= MAX_PARSE_BLOCK_DEPTH {
            return Err(ParseError::NestingLimitExceeded {
                loc: self.loc(),
                limit: MAX_PARSE_BLOCK_DEPTH,
            });
        }
        if self.out_of_stack() {
            return Err(self.recursion_limit_exceeded());
        }
        self.block_depth += 1;
        let result = self.parse_block_inner(contracts);
        self.block_depth -= 1;
        result
    }

    fn parse_block_inner(
        &mut self,
        mut contracts: Option<&mut Vec<ContractClause>>,
    ) -> Result<Vec<Stmt>, ParseError> {
        self.expect(TokenKind::Indent, "indented block")?;
        let mut stmts = Vec::new();
        loop {
            self.skip_nl();
            if matches!(self.peek(), TokenKind::Dedent | TokenKind::Eof) {
                break;
            }
            if contracts.is_some() {
                if let Some(kind) = self.peek_contract_clause() {
                    let clause = self.parse_contract_clause(kind)?;
                    if let Some(list) = contracts.as_mut() {
                        list.push(clause);
                    }
                    continue;
                }
            } else if let Some(clause) = self.misplaced_contract_clause() {
                // Card AZ-0097: a clause is written on a line of the body of a
                // function, never in a block that is not such a body.
                return Err(self.contract_outside_function_error(clause));
            }
            if self.at_mem_explicit_block() {
                stmts.extend(self.parse_mem_explicit_block()?);
            } else {
                stmts.push(self.parse_stmt()?);
            }
        }
        self.eat(&TokenKind::Dedent);
        if contracts.is_some() && stmts.is_empty() {
            return Err(ParseError::Expected {
                loc: self.loc(),
                expected: "a statement of the body of the function (`pass` for an empty body)"
                    .to_string(),
                got: format!("{:?}", self.peek()),
            });
        }
        Ok(stmts)
    }

    fn parse_expr(&mut self) -> Result<Expr, ParseError> {
        self.parse_nested(Self::parse_expr_inner)
    }

    fn parse_expr_inner(&mut self) -> Result<Expr, ParseError> {
        let e = self.parse_pipeline()?;
        if matches!(self.peek(), TokenKind::If) {
            let s = e.span;
            self.advance();
            let c = self.parse_pipeline()?;
            self.expect(TokenKind::Else, "`else`")?;
            let el = self.parse_expr()?;
            let end = el.span;
            return Ok(Spanned::new(
                ExprKind::IfExpr {
                    condition: Box::new(c),
                    then_expr: Box::new(e),
                    else_expr: Box::new(el),
                },
                s.merge(end),
            ));
        }
        Ok(e)
    }

    /// Pipeline and null-coalescing — lowest-precedence binary operators.
    /// `a |> f` calls f(a). `a ?? b` returns b if a is null.
    /// Both are left-associative.
    fn parse_pipeline(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_null_coalesce()?;
        let mut left_depth = expr_depth(&left);
        loop {
            if matches!(self.peek(), TokenKind::Pipeline) {
                let start = left.span;
                self.advance(); // consume |>
                let parsed_target = self.parse_null_coalesce()?;
                let end = parsed_target.span;
                let (callee, extra_args) = match parsed_target.node {
                    ExprKind::Call {
                        callee,
                        args,
                        kwargs,
                    } => {
                        if !kwargs.is_empty() {
                            return Err(ParseError::InvalidCallArguments {
                                loc: self.loc(),
                                message: "keyword arguments are not supported in pipeline targets"
                                    .into(),
                            });
                        }
                        (*callee, args)
                    }
                    node => (Spanned::new(node, end), Vec::new()),
                };
                let target_depth =
                    expr_depth(&callee).max(extra_args.iter().map(expr_depth).max().unwrap_or(0));
                left_depth = self.chain_depth(left_depth, target_depth)?;
                left = Spanned::new(
                    ExprKind::Pipeline {
                        input: Box::new(left),
                        callee: Box::new(callee),
                        extra_args,
                    },
                    start.merge(end),
                );
            } else {
                break;
            }
        }
        Ok(left)
    }

    fn parse_null_coalesce(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_or()?;
        let mut left_depth = expr_depth(&left);
        loop {
            if matches!(self.peek(), TokenKind::NullCoalesce) {
                let s = left.span;
                self.advance(); // consume ??
                let right = self.parse_or()?;
                let end = right.span;
                left_depth = self.chain_depth(left_depth, expr_depth(&right))?;
                left = Spanned::new(
                    ExprKind::NullCoalesce {
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    s.merge(end),
                );
            } else {
                break;
            }
        }
        Ok(left)
    }

    fn parse_or(&mut self) -> Result<Expr, ParseError> {
        bin!(self, parse_and, Or => BinOp::Or)
    }
    fn parse_and(&mut self) -> Result<Expr, ParseError> {
        bin!(self, parse_not, And => BinOp::And)
    }
    fn parse_not(&mut self) -> Result<Expr, ParseError> {
        if matches!(self.peek(), TokenKind::Not) {
            let s = self.span();
            self.advance();
            let o = self.parse_nested(Self::parse_not)?;
            let e = o.span;
            Ok(Spanned::new(
                ExprKind::UnaryOp {
                    op: UnaryOp::Not,
                    operand: Box::new(o),
                },
                s.merge(e),
            ))
        } else {
            self.parse_cmp()
        }
    }
    fn parse_cmp(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_range()?;
        let mut left_depth = expr_depth(&left);
        let mut compared = false;
        loop {
            // A comparison takes two operands: `a < b < c` does not chain. Once
            // a comparison is built, a second comparison operator is the error,
            // at its own position; the replacement is `a < b and b < c`.
            if compared && self.peek_starts_comparison() {
                return Err(ParseError::ChainedComparison { loc: self.loc() });
            }
            let op = match self.peek() {
                TokenKind::Eq => BinOp::Eq,
                TokenKind::Ne => BinOp::Ne,
                TokenKind::Lt => BinOp::Lt,
                TokenKind::Le => BinOp::Le,
                TokenKind::Gt => BinOp::Gt,
                TokenKind::Ge => BinOp::Ge,
                TokenKind::In => BinOp::In,
                TokenKind::Is => {
                    compared = true;
                    let s = left.span;
                    self.advance();
                    if matches!(self.peek(), TokenKind::Not) {
                        self.advance();
                        let r = self.parse_range()?;
                        let e = r.span;
                        left_depth = self.chain_depth(left_depth, expr_depth(&r))?;
                        left = Spanned::new(
                            ExprKind::BinOp {
                                left: Box::new(left),
                                op: BinOp::IsNot,
                                right: Box::new(r),
                            },
                            s.merge(e),
                        );
                    } else {
                        let r = self.parse_range()?;
                        let e = r.span;
                        left_depth = self.chain_depth(left_depth, expr_depth(&r))?;
                        left = Spanned::new(
                            ExprKind::BinOp {
                                left: Box::new(left),
                                op: BinOp::Is,
                                right: Box::new(r),
                            },
                            s.merge(e),
                        );
                    }
                    continue;
                }
                TokenKind::Not => {
                    compared = true;
                    let s = left.span;
                    self.advance();
                    self.expect(TokenKind::In, "`in`")?;
                    let r = self.parse_range()?;
                    let e = r.span;
                    left_depth = self.chain_depth(left_depth, expr_depth(&r))?;
                    left = Spanned::new(
                        ExprKind::BinOp {
                            left: Box::new(left),
                            op: BinOp::NotIn,
                            right: Box::new(r),
                        },
                        s.merge(e),
                    );
                    continue;
                }
                _ => break,
            };
            compared = true;
            let s = left.span;
            self.advance();
            let r = self.parse_range()?;
            let e = r.span;
            left_depth = self.chain_depth(left_depth, expr_depth(&r))?;
            left = Spanned::new(
                ExprKind::BinOp {
                    left: Box::new(left),
                    op,
                    right: Box::new(r),
                },
                s.merge(e),
            );
        }
        Ok(left)
    }
    /// True when the next tokens start a comparison: `==`, `!=`, `<`, `<=`, `>`,
    /// `>=`, `in`, `is` (with or without `not`) or `not in`. A `not` of another
    /// kind keeps the diagnostic of the comparison that expects `in` after it.
    fn peek_starts_comparison(&self) -> bool {
        match self.peek() {
            TokenKind::Eq
            | TokenKind::Ne
            | TokenKind::Lt
            | TokenKind::Le
            | TokenKind::Gt
            | TokenKind::Ge
            | TokenKind::In
            | TokenKind::Is => true,
            TokenKind::Not => matches!(
                self.tokens.get(self.pos + 1).map(|token| &token.kind),
                Some(TokenKind::In)
            ),
            _ => false,
        }
    }
    /// `a..b`: the inclusive range literal (design AZ-0027, section 4). It
    /// sits between `|` and the comparisons, so `1..n - 1` is `1..(n - 1)`
    /// and `i in 1..n` tests membership in the list. It is not associative:
    /// `1..5..7` is an error at the second `..`.
    fn parse_range(&mut self) -> Result<Expr, ParseError> {
        let start = self.parse_bitor()?;
        if !matches!(self.peek(), TokenKind::DotDot) {
            return Ok(start);
        }
        self.advance();
        let end = self.parse_bitor()?;
        if matches!(self.peek(), TokenKind::DotDot) {
            return Err(ParseError::UnexpectedToken {
                loc: self.loc(),
                token: "`..`".to_owned(),
            });
        }
        let span = start.span.merge(end.span);
        Ok(Spanned::new(
            ExprKind::Range {
                start: Box::new(start),
                end: Box::new(end),
            },
            span,
        ))
    }
    fn parse_bitor(&mut self) -> Result<Expr, ParseError> {
        bin!(self, parse_bitxor, Pipe => BinOp::BitOr)
    }
    fn parse_bitxor(&mut self) -> Result<Expr, ParseError> {
        bin!(self, parse_bitand, Caret => BinOp::BitXor)
    }
    fn parse_bitand(&mut self) -> Result<Expr, ParseError> {
        bin!(self, parse_shift, Amp => BinOp::BitAnd)
    }
    fn parse_shift(&mut self) -> Result<Expr, ParseError> {
        bin!(self, parse_add, LtLt => BinOp::Shl, GtGt => BinOp::Shr)
    }
    fn parse_add(&mut self) -> Result<Expr, ParseError> {
        bin!(self, parse_mul, Plus => BinOp::Add, Minus => BinOp::Sub)
    }
    fn parse_mul(&mut self) -> Result<Expr, ParseError> {
        bin!(self, parse_unary, Star => BinOp::Mul, Slash => BinOp::Div, SlashSlash => BinOp::FloorDiv, Percent => BinOp::Mod)
    }
    fn parse_unary(&mut self) -> Result<Expr, ParseError> {
        match self.peek() {
            TokenKind::Minus => {
                let s = self.span();
                self.advance();
                let o = self.parse_nested(Self::parse_unary)?;
                let e = o.span;
                Ok(Spanned::new(
                    ExprKind::UnaryOp {
                        op: UnaryOp::Neg,
                        operand: Box::new(o),
                    },
                    s.merge(e),
                ))
            }
            TokenKind::Tilde => {
                let s = self.span();
                self.advance();
                let o = self.parse_nested(Self::parse_unary)?;
                let e = o.span;
                Ok(Spanned::new(
                    ExprKind::UnaryOp {
                        op: UnaryOp::BitNot,
                        operand: Box::new(o),
                    },
                    s.merge(e),
                ))
            }
            TokenKind::Await => {
                let s = self.span();
                self.advance();
                let o = self.parse_nested(Self::parse_unary)?;
                let e = o.span;
                Ok(Spanned::new(ExprKind::Await(Box::new(o)), s.merge(e)))
            }
            // `&place`: the shared borrow of the explicit domain. It takes the
            // operand a unary operator takes, so `&a.b`, `&a[0]` and `&*r`
            // borrow the place and `&a + b` is `(&a) + b`. The exclusive
            // borrow `&mut` waits for a later slice: refused at its `mut`.
            TokenKind::Amp => {
                let s = self.span();
                self.advance();
                if self.at_name("mut") {
                    return Err(ParseError::Expected {
                        loc: self.loc(),
                        expected: "a place after `&`: the exclusive borrow `&mut` is not \
                                  admitted yet, the shared borrow `&place` is"
                            .to_owned(),
                        got: "`mut`".to_owned(),
                    });
                }
                let o = self.parse_nested(Self::parse_unary)?;
                let e = o.span;
                Ok(Spanned::new(
                    ExprKind::Borrow { place: Box::new(o) },
                    s.merge(e),
                ))
            }
            // `*place`: a read through an owner or a reference of the explicit
            // domain. `*` is a binary operator otherwise, so a prefix `*` is
            // never ambiguous; `**` is the power, a token of its own.
            TokenKind::Star => {
                let s = self.span();
                self.advance();
                let o = self.parse_nested(Self::parse_unary)?;
                let e = o.span;
                Ok(Spanned::new(ExprKind::Deref(Box::new(o)), s.merge(e)))
            }
            _ => self.parse_power(),
        }
    }
    fn parse_power(&mut self) -> Result<Expr, ParseError> {
        let b = self.parse_postfix()?;
        if matches!(self.peek(), TokenKind::StarStar) {
            let s = b.span;
            self.advance();
            let e = self.parse_nested(Self::parse_unary)?;
            let end = e.span;
            Ok(Spanned::new(
                ExprKind::BinOp {
                    left: Box::new(b),
                    op: BinOp::Pow,
                    right: Box::new(e),
                },
                s.merge(end),
            ))
        } else {
            Ok(b)
        }
    }
    fn parse_postfix(&mut self) -> Result<Expr, ParseError> {
        let mut e = self.parse_primary()?;
        let mut e_depth = expr_depth(&e);
        loop {
            let s = e.span;
            match self.peek() {
                TokenKind::Dot => {
                    self.advance();
                    // "repeat" is a loop keyword, but the interpreter also
                    // exposes it as a string method. Permit it in member
                    // position without making it a valid general identifier.
                    let f = if matches!(self.peek(), TokenKind::Repeat) {
                        self.advance();
                        "repeat".to_string()
                    } else {
                        self.expect_ident()?
                    };
                    let end = self.last_span();
                    e_depth = self.chain_depth(e_depth, 0)?;
                    e = Spanned::new(
                        ExprKind::Attr {
                            object: Box::new(e),
                            field: f,
                        },
                        s.merge(end),
                    );
                }
                TokenKind::LBracket => {
                    self.advance();
                    // `xs[a]` is an index. A `:` right after `[` or right after the
                    // first expression makes a slice: `xs[a:b]`, `xs[a:]`, `xs[:b]`,
                    // `xs[:]`, `xs[a:b:c]`, `xs[::c]` and `xs[::-1]`.
                    let first = if matches!(self.peek(), TokenKind::Colon) {
                        None
                    } else {
                        Some(self.parse_expr()?)
                    };
                    let (node, depth) = match (first, matches!(self.peek(), TokenKind::Colon)) {
                        (Some(index), false) => {
                            let depth = expr_depth(&index);
                            (
                                ExprKind::Index {
                                    object: Box::new(e),
                                    index: Box::new(index),
                                },
                                depth,
                            )
                        }
                        (start, _) => {
                            let (start, end, step) = self.parse_slice_rest(start)?;
                            let depth = slice_depth(&start, &end, &step);
                            (
                                ExprKind::Slice {
                                    object: Box::new(e),
                                    start,
                                    end,
                                    step,
                                },
                                depth,
                            )
                        }
                    };
                    let end = self.expect(TokenKind::RBracket, "`]`")?.span;
                    e_depth = self.chain_depth(e_depth, depth)?;
                    e = Spanned::new(node, s.merge(end));
                }
                TokenKind::LParen => {
                    self.advance();
                    let (args, kwargs) = self.parse_call_args()?;
                    let end = self.expect(TokenKind::RParen, "`)`")?.span;
                    let arg_depth = args
                        .iter()
                        .map(expr_depth)
                        .chain(kwargs.iter().map(|(_, value)| expr_depth(value)))
                        .max()
                        .unwrap_or(0);
                    e_depth = self.chain_depth(e_depth, arg_depth)?;
                    e = Spanned::new(
                        ExprKind::Call {
                            callee: Box::new(e),
                            args,
                            kwargs,
                        },
                        s.merge(end),
                    );
                }
                _ => break,
            }
        }
        // Two string literals written one after the other are not joined (Azro
        // takes no rule of Python for adjacent literals): the second one is the
        // error, and `+` concatenates.
        if matches!(e.node, ExprKind::Str(_) | ExprKind::InterpStr(_))
            && matches!(self.peek(), TokenKind::Str(_) | TokenKind::InterpStr(_))
        {
            return Err(ParseError::AdjacentStringLiterals { loc: self.loc() });
        }
        Ok(e)
    }
    /// The rest of a slice after its optional start, with its first `:` as the
    /// current token: an optional end, then an optional `:` with an optional
    /// step. A bound or a step that is not written is `None`. The closing `]`
    /// is left to the caller, as it is for an index.
    fn parse_slice_rest(&mut self, start: Option<Expr>) -> Result<SliceParts, ParseError> {
        self.expect(TokenKind::Colon, "`:`")?;
        let end = if matches!(self.peek(), TokenKind::Colon | TokenKind::RBracket) {
            None
        } else {
            Some(Box::new(self.parse_expr()?))
        };
        let step = if self.eat(&TokenKind::Colon) {
            if matches!(self.peek(), TokenKind::RBracket) {
                None
            } else {
                Some(Box::new(self.parse_expr()?))
            }
        } else {
            None
        };
        Ok((start.map(Box::new), end, step))
    }
    fn parse_primary(&mut self) -> Result<Expr, ParseError> {
        // `alloc T(v) [align A]`, the initializer of an owner of the explicit
        // domain; a call of a function named `alloc` is a call.
        if self.at_alloc() {
            return self.parse_alloc();
        }
        let start = self.span();
        match self.peek().clone() {
            TokenKind::Int(n) => {
                self.advance();
                Ok(Spanned::new(ExprKind::Int(n), start))
            }
            TokenKind::Float(f) => {
                self.advance();
                Ok(Spanned::new(ExprKind::Float(f), start))
            }
            TokenKind::Bool(b) => {
                self.advance();
                Ok(Spanned::new(ExprKind::Bool(b), start))
            }
            TokenKind::Str(s) => {
                self.advance();
                Ok(Spanned::new(ExprKind::Str(s), start))
            }
            TokenKind::InterpStr(parts) => {
                // `$"x is $None"` names a variable with a spelling that left
                // the language: it is rejected like the spelling.
                if let Some(spelling) = interpolation_spelling(&parts) {
                    return Err(self.removed_spelling_error(spelling));
                }
                self.advance();
                let mut result: Vec<InterpPart> = Vec::new();
                for (i, part) in parts.into_iter().enumerate() {
                    if i % 2 == 0 {
                        result.push(InterpPart::Lit(part));
                    } else {
                        result.push(InterpPart::Var(part));
                    }
                }
                Ok(Spanned::new(ExprKind::InterpStr(result), start))
            }
            TokenKind::None => {
                self.advance();
                Ok(Spanned::new(ExprKind::None, start))
            }
            TokenKind::Removed(spelling) => Err(self.removed_spelling_error(spelling)),
            TokenKind::Ident(n) => {
                self.advance();
                // `type Pair = 3` reads as a declaration of a type. `type` is a
                // function and the language has no declaration of a type, so the
                // name that follows the word is the error.
                if n == "type" && matches!(self.peek(), TokenKind::Ident(_)) {
                    return Err(ParseError::TypeBeforeName { loc: self.loc() });
                }
                // Check for => arrow lambda: x => x * 2
                if matches!(self.peek(), TokenKind::FatArrow) {
                    self.advance(); // consume =>
                    let body = self.parse_expr()?;
                    let end = body.span;
                    let params = vec![Param {
                        name: n,
                        ty: None,
                        default: None,
                    }];
                    return Ok(Spanned::new(
                        ExprKind::Lambda {
                            params,
                            body: Box::new(body),
                        },
                        start.merge(end),
                    ));
                }
                Ok(Spanned::new(ExprKind::Name(n), start))
            }
            TokenKind::LParen => {
                self.advance();
                // Check for (params) => body arrow lambda
                let saved = self.pos;
                if let Ok(params) = self.parse_params()
                    && matches!(self.peek(), TokenKind::RParen)
                {
                    self.advance();
                    if matches!(self.peek(), TokenKind::FatArrow) {
                        self.advance();
                        self.validate_params(&params)?;
                        let body = self.parse_expr()?;
                        let end = body.span;
                        return Ok(Spanned::new(
                            ExprKind::Lambda {
                                params,
                                body: Box::new(body),
                            },
                            start.merge(end),
                        ));
                    }
                }
                self.pos = saved;
                // Regular parenthesized expr
                if self.eat(&TokenKind::RParen) {
                    return Ok(Spanned::new(
                        ExprKind::Tuple(vec![]),
                        start.merge(self.last_span()),
                    ));
                }
                let first = self.parse_expr()?;
                if self.eat(&TokenKind::Comma) {
                    let mut items = vec![first];
                    while !matches!(self.peek(), TokenKind::RParen | TokenKind::Eof) {
                        items.push(self.parse_expr()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    let end = self.expect(TokenKind::RParen, "`)`")?.span;
                    Ok(Spanned::new(ExprKind::Tuple(items), start.merge(end)))
                } else {
                    self.expect(TokenKind::RParen, "`)`")?;
                    Ok(first)
                }
            }
            TokenKind::LBracket => {
                self.advance();
                let mut items = Vec::new();
                while !matches!(self.peek(), TokenKind::RBracket | TokenKind::Eof) {
                    items.push(self.parse_expr()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let end = self.expect(TokenKind::RBracket, "`]`")?.span;
                Ok(Spanned::new(ExprKind::List(items), start.merge(end)))
            }
            TokenKind::LBrace => {
                self.advance();
                let mut pairs = Vec::new();
                while !matches!(self.peek(), TokenKind::RBrace | TokenKind::Eof) {
                    let k = self.parse_expr()?;
                    self.expect(TokenKind::Colon, "`:`")?;
                    let v = self.parse_expr()?;
                    pairs.push((k, v));
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let end = self.expect(TokenKind::RBrace, "`}`")?.span;
                Ok(Spanned::new(ExprKind::Dict(pairs), start.merge(end)))
            }
            TokenKind::Lambda => {
                self.advance();
                let params = self.parse_params_no_parens()?;
                self.validate_params(&params)?;
                self.expect(TokenKind::Colon, "`:`")?;
                let body = self.parse_expr()?;
                let end = body.span;
                Ok(Spanned::new(
                    ExprKind::Lambda {
                        params,
                        body: Box::new(body),
                    },
                    start.merge(end),
                ))
            }
            // In an expression, a `@verify` token is a directive outside the head of the file.
            TokenKind::Verify => Err(self.verify_directive_error(MISPLACED_DIRECTIVE)),
            _ => Err(ParseError::UnexpectedToken {
                loc: self.loc(),
                token: format!("{:?}", self.peek()),
            }),
        }
    }
    fn expect_ident(&mut self) -> Result<String, ParseError> {
        if matches!(self.peek(), TokenKind::Verify) {
            return Err(self.verify_directive_error(MISPLACED_DIRECTIVE));
        }
        match self.peek().clone() {
            TokenKind::Ident(s) => {
                self.advance();
                Ok(s)
            }
            // A spelling that left the language is never a name.
            TokenKind::Removed(spelling) => Err(self.removed_spelling_error(spelling)),
            _ => Err(ParseError::Expected {
                loc: self.loc(),
                expected: "identifier".into(),
                got: format!("{:?}", self.peek()),
            }),
        }
    }
    /// The error for a spelling that left the language (card AZ-0049), at the
    /// token that carries it: the diagnostic names the spelling and the one
    /// that stays. The lexer emits the five spellings below alone; a token of
    /// the kind with another spelling, which a caller of [`Parser::new`] may
    /// build, is refused like a token of no kind the grammar knows (AZ-0163).
    fn removed_spelling_error(&self, spelling: &'static str) -> ParseError {
        let kept = match spelling {
            "def" => "`fn`",
            "True" => "`true`",
            "False" => "`false`",
            "none" | "None" => "`null`",
            other => {
                return ParseError::Expected {
                    loc: self.loc(),
                    expected: format!("a spelling of the language (`{other}` is not one)"),
                    got: format!("`{other}`"),
                };
            }
        };
        ParseError::Expected {
            loc: self.loc(),
            expected: format!("{kept} (`{spelling}` left the language)"),
            got: format!("`{spelling}`"),
        }
    }
    /// The message for a function header written without its parentheses. The
    /// names of the parameters are consumed, so that the message gives the kept
    /// form exactly when every parameter is a plain name; a type or a default
    /// makes it general.
    fn message_header_without_parens(&mut self, name: &str) -> String {
        let mut names = Vec::new();
        while let TokenKind::Ident(n) = self.peek().clone() {
            names.push(n);
            self.advance();
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        if names.is_empty() {
            return format!(
                "the parentheses of a function are required, also for a function without parameter: write `fn {name}()`"
            );
        }
        // The names are followed by the end of the line, of the file or of
        // the block, or by the arrow of a return type: the kept form is
        // exact (AZ-0189); anything else — a type, a default — makes it
        // general.
        if !(matches!(self.peek(), TokenKind::Arrow) || self.at_end_of_line()) {
            return format!("the parameters of `fn {name}` are written between parentheses");
        }
        let list = names.join(", ");
        format!(
            "the parameters of a function are written between parentheses: `fn {name} {list}` left the language; write `fn {name}({list})`"
        )
    }
    fn parse_params(&mut self) -> Result<Vec<Param>, ParseError> {
        let mut p = Vec::new();
        while !matches!(self.peek(), TokenKind::RParen | TokenKind::Eof) {
            p.push(self.parse_param()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(p)
    }
    fn validate_params(&self, params: &[Param]) -> Result<(), ParseError> {
        let mut names = std::collections::HashSet::new();
        let mut saw_default = false;
        for param in params {
            if !names.insert(param.name.as_str()) {
                return Err(ParseError::InvalidFunctionParameters {
                    loc: self.loc(),
                    message: format!("parameter '{}' is declared more than once", param.name),
                });
            }
            if param.default.is_some() {
                saw_default = true;
            } else if saw_default {
                return Err(ParseError::InvalidFunctionParameters {
                    loc: self.loc(),
                    message: format!(
                        "required parameter '{}' cannot follow a parameter with a default",
                        param.name
                    ),
                });
            }
        }
        Ok(())
    }

    fn parse_params_no_parens(&mut self) -> Result<Vec<Param>, ParseError> {
        let mut p = Vec::new();
        while matches!(self.peek(), TokenKind::Ident(_)) {
            let name = self.expect_ident()?;
            let def = if self.eat(&TokenKind::Assign) {
                Some(self.parse_or()?)
            } else {
                None
            };
            p.push(Param {
                name,
                ty: None,
                default: def,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(p)
    }
    fn parse_param(&mut self) -> Result<Param, ParseError> {
        let name = self.expect_ident()?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type()?)
        } else {
            None
        };
        let def = if self.eat(&TokenKind::Assign) {
            Some(self.parse_expr()?)
        } else {
            None
        };
        Ok(Param {
            name,
            ty,
            default: def,
        })
    }
    fn parse_call_args(&mut self) -> Result<CallArgs, ParseError> {
        let mut args = Vec::new();
        let mut kwargs = Vec::new();
        let mut keyword_names = std::collections::HashSet::new();
        let mut saw_keyword = false;
        while !matches!(self.peek(), TokenKind::RParen | TokenKind::Eof) {
            if let TokenKind::Ident(name) = self.peek().clone() {
                let saved = self.pos;
                self.advance();
                if matches!(self.peek(), TokenKind::Assign) {
                    self.advance();
                    if !keyword_names.insert(name.clone()) {
                        return Err(ParseError::InvalidCallArguments {
                            loc: self.loc(),
                            message: format!("keyword '{}' is supplied more than once", name),
                        });
                    }
                    saw_keyword = true;
                    let value = self.parse_expr()?;
                    kwargs.push((name, value));
                } else {
                    self.pos = saved;
                    if saw_keyword {
                        return Err(ParseError::InvalidCallArguments {
                            loc: self.loc(),
                            message: "positional arguments cannot follow keyword arguments".into(),
                        });
                    }
                    args.push(self.parse_expr()?);
                }
            } else {
                if saw_keyword {
                    return Err(ParseError::InvalidCallArguments {
                        loc: self.loc(),
                        message: "positional arguments cannot follow keyword arguments".into(),
                    });
                }
                args.push(self.parse_expr()?);
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok((args, kwargs))
    }
    fn parse_type(&mut self) -> Result<TypeExpr, ParseError> {
        self.parse_nested(Self::parse_type_inner)
    }

    fn parse_type_inner(&mut self) -> Result<TypeExpr, ParseError> {
        let name = self.expect_ident()?;
        if self.eat(&TokenKind::LBracket) {
            let mut args = vec![self.parse_type()?];
            while self.eat(&TokenKind::Comma) {
                args.push(self.parse_type()?);
            }
            self.expect(TokenKind::RBracket, "`]`")?;
            Ok(TypeExpr::Generic { base: name, args })
        } else if self.eat(&TokenKind::Question) {
            Ok(TypeExpr::Optional(Box::new(TypeExpr::Name(name))))
        } else {
            Ok(TypeExpr::Name(name))
        }
    }
}

/// True when a token of this kind starts the expression of a `requires` or
/// `ensures` clause: any expression of the language does (card AZ-0097), also
/// one in parentheses, a list and a negation, although after a name these
/// three also start a call, an index and a subtraction.
/// A type annotation as the source writes it, for a diagnostic.
fn type_text(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Name(name) => name.clone(),
        TypeExpr::Generic { base, args } => format!(
            "{}<{}>",
            base,
            args.iter().map(type_text).collect::<Vec<_>>().join(", ")
        ),
        TypeExpr::Optional(inner) => format!("{}?", type_text(inner)),
        TypeExpr::Fn { params, ret } => format!(
            "({}) -> {}",
            params.iter().map(type_text).collect::<Vec<_>>().join(", "),
            type_text(ret)
        ),
    }
}

fn starts_clause_expression(kind: &TokenKind) -> bool {
    starts_expression_after_a_name(kind)
        || matches!(
            kind,
            TokenKind::LParen | TokenKind::LBracket | TokenKind::Minus
        )
}

/// True when a token of this kind starts an expression and cannot continue an
/// operation on the name before it. Outside the body of a function, a line
/// that starts with `requires` or `ensures` followed by such a token cannot be
/// an expression statement: it is a clause written outside a function.
fn starts_expression_after_a_name(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Int(_)
            | TokenKind::Float(_)
            | TokenKind::Str(_)
            | TokenKind::InterpStr(_)
            | TokenKind::Bool(_)
            | TokenKind::None
            | TokenKind::Ident(_)
            | TokenKind::Removed(_)
            | TokenKind::LBrace
            | TokenKind::Lambda
            | TokenKind::Tilde
            | TokenKind::Not
            | TokenKind::Await
    )
}

macro_rules! bin {
    ($self:expr, $next:ident, $($tok:ident => $op:expr),+) => {{
        let mut left = $self.$next()?;
        let mut left_depth = expr_depth(&left);
        loop { let op = match $self.peek() { $(TokenKind::$tok => $op,)+ _ => break, }; let s = left.span; $self.advance(); let r = $self.$next()?; let e = r.span; left_depth = $self.chain_depth(left_depth, expr_depth(&r))?; left = Spanned::new(ExprKind::BinOp { left: Box::new(left), op, right: Box::new(r) }, s.merge(e)); }
        Ok(left)
    }};
}
use bin;

/// Approximate address of the current stack frame. Stacks grow downwards on
/// every supported target, so a smaller value means more stack in use.
#[inline(never)]
fn stack_pointer() -> usize {
    let marker = 0u8;
    std::hint::black_box(&marker) as *const u8 as usize
}

/// Number of nodes on the deepest path of an expression tree (a leaf is 1),
/// computed with an explicit stack so that a chain of any length can be
/// measured before the parser rejects it. Parameter defaults are separate
/// roots for the interpreter and are bounded by `parse_nested` instead.
fn expr_depth(expr: &Expr) -> usize {
    let mut deepest = 0;
    let mut pending = vec![(expr, 1usize)];
    while let Some((expr, depth)) = pending.pop() {
        deepest = deepest.max(depth);
        let child = depth + 1;
        match &expr.node {
            ExprKind::BinOp { left, right, .. } | ExprKind::NullCoalesce { left, right } => {
                pending.push((&**left, child));
                pending.push((&**right, child));
            }
            ExprKind::UnaryOp { operand, .. }
            | ExprKind::Await(operand)
            | ExprKind::Borrow { place: operand }
            | ExprKind::Deref(operand) => {
                pending.push((&**operand, child));
            }
            ExprKind::Alloc { value, .. } => {
                pending.push((&**value, child));
            }
            ExprKind::Attr { object, .. } | ExprKind::Lambda { body: object, .. } => {
                pending.push((&**object, child));
            }
            ExprKind::Call {
                callee,
                args,
                kwargs,
            } => {
                pending.push((&**callee, child));
                pending.extend(args.iter().map(|arg| (arg, child)));
                pending.extend(kwargs.iter().map(|(_, value)| (value, child)));
            }
            ExprKind::Index { object, index } => {
                pending.push((&**object, child));
                pending.push((&**index, child));
            }
            ExprKind::Slice {
                object,
                start,
                end,
                step,
            } => {
                pending.push((&**object, child));
                pending.extend(start.iter().chain(end).chain(step).map(|b| (&**b, child)));
            }
            ExprKind::Range { start, end } => {
                pending.push((&**start, child));
                pending.push((&**end, child));
            }
            ExprKind::List(items) | ExprKind::Tuple(items) => {
                pending.extend(items.iter().map(|item| (item, child)));
            }
            ExprKind::Dict(pairs) => {
                pending.extend(
                    pairs
                        .iter()
                        .flat_map(|(key, value)| [(key, child), (value, child)]),
                );
            }
            ExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => {
                pending.push((&**condition, child));
                pending.push((&**then_expr, child));
                pending.push((&**else_expr, child));
            }
            ExprKind::Pipeline {
                input,
                callee,
                extra_args,
                ..
            } => {
                pending.push((&**input, child));
                pending.push((&**callee, child));
                pending.extend(extra_args.iter().map(|arg| (arg, child)));
            }
            _ => {}
        }
    }
    deepest
}

/// The optional start, end and step of a slice, as `ExprKind::Slice` holds
/// them: a bound or a step that the source omits is `None`.
type SliceParts = (Option<Box<Expr>>, Option<Box<Expr>>, Option<Box<Expr>>);

/// Depth of the deepest bound or step written in a slice, 0 when none is; the
/// object is counted by the chain step that builds the slice.
fn slice_depth(
    start: &Option<Box<Expr>>,
    end: &Option<Box<Expr>>,
    step: &Option<Box<Expr>>,
) -> usize {
    [start, end, step]
        .iter()
        .filter_map(|bound| bound.as_deref().map(expr_depth))
        .max()
        .unwrap_or(0)
}

fn expr_to_target(e: Expr) -> Option<AssignTarget> {
    match e.node {
        ExprKind::Name(n) => Some(AssignTarget::Name(n)),
        ExprKind::Index { object, index } => Some(AssignTarget::Index { object, index }),
        ExprKind::Attr { object, field } => Some(AssignTarget::Attr { object, field }),
        _ => None,
    }
}

/// Implicit return: if the last statement of a function body is a bare
/// expression (no `return` keyword was used anywhere), append a `Return`
/// statement that returns the last expression's value.
///
/// This makes functions terser — instead of:
///   fn square(n):
///       return n * n
/// you can write:
///   fn square(n):
///       n * n
///
/// If an explicit `return` exists anywhere in the body, no implicit return
/// is added (the explicit return takes precedence).
///
/// If the last statement is an `if`/`unless`/`match`, the implicit return
/// is propagated into each branch (so each branch's last expression becomes
/// a return).
fn apply_implicit_return(body: &mut [Stmt]) {
    // If body is empty, do nothing
    if body.is_empty() {
        return;
    }

    // Check if any statement in the body uses an explicit `return`.
    let has_explicit_return = body.iter().any(|s| matches!(s.node, StmtKind::Return(_)));

    if has_explicit_return {
        return;
    }

    let last_idx = body.len() - 1;
    let last_span = body[last_idx].span;

    match &mut body[last_idx].node {
        StmtKind::Expr(expr) => {
            let expr = expr.clone();
            body[last_idx] = Spanned::new(StmtKind::Return(Some(expr)), last_span);
        }
        // Propagate implicit return into if/elif/else branches
        StmtKind::If {
            then_body,
            elif_clauses,
            else_body,
            ..
        } => {
            apply_implicit_return(then_body);
            for (_, b) in elif_clauses {
                apply_implicit_return(b);
            }
            if let Some(b) = else_body {
                apply_implicit_return(b);
            }
        }
        StmtKind::Unless {
            body: b, else_body, ..
        } => {
            apply_implicit_return(b);
            if let Some(eb) = else_body {
                apply_implicit_return(eb);
            }
        }
        StmtKind::Match {
            arms, else_body, ..
        } => {
            for arm in arms.iter_mut() {
                apply_implicit_return(&mut arm.body);
            }
            if let Some(b) = else_body {
                apply_implicit_return(b);
            }
        }
        // For other statement types (assignments, loops, etc.) we don't
        // add a return — the function returns None.
        _ => {}
    }
}

pub fn parse(src: &str) -> Result<Module, azro_diagnostics::AzroError> {
    let tokens = lex(src)?;
    let mut p = Parser::new(tokens, src);
    Ok(p.parse_module()?)
}

/// The three invalid forms that the parser rejects with a text of their own:
/// a chained comparison, two string literals one after the other, and `type`
/// followed by a name. Each error carries the position of the token at fault.
#[cfg(test)]
mod invalid_form_tests {
    use crate::parse;
    use azro_ast::{BinOp, ExprKind, StmtKind};
    use azro_diagnostics::{AzroError, Location, ParseError};

    /// The parse error of a source that must not parse.
    fn parse_error(source: &str) -> ParseError {
        match parse(source) {
            Err(AzroError::Parse(error)) => error,
            other => panic!("{source:?} must not parse, got {other:?}"),
        }
    }

    /// The position carried by one of the three errors.
    fn location_of(source: &str) -> Location {
        match parse_error(source) {
            ParseError::ChainedComparison { loc }
            | ParseError::AdjacentStringLiterals { loc }
            | ParseError::TypeBeforeName { loc } => loc,
            other => panic!("{source:?} gives another parse error, {other:?}"),
        }
    }

    #[test]
    fn chained_comparison_is_an_error_at_the_second_comparison_operator() {
        assert_eq!(location_of("? 1 < 2 < 3"), Location { line: 1, column: 9 });
        // Every comparison operator shares one level: a second one is the same
        // error, at the line and the column of that operator.
        for source in [
            "? 1 == 2 == 3",
            "? 1 != 2 < 3",
            "? 1 <= 2 >= 3",
            "? 1 > 2 in [3]",
            "? 1 is 2 is 3",
            "? 1 is 2 is not 3",
            "? 1 not in [2] not in [3]",
        ] {
            assert!(
                matches!(parse_error(source), ParseError::ChainedComparison { .. }),
                "{source:?}"
            );
        }
        assert_eq!(
            location_of("let a = 1\n? a < 2 < 3\n"),
            Location { line: 2, column: 9 }
        );
    }

    #[test]
    fn adjacent_string_literals_are_an_error_at_the_second_literal() {
        assert_eq!(
            location_of("? \"a\" \"b\""),
            Location { line: 1, column: 7 }
        );
        for source in [
            "? \"a\" $\"b\"",
            "? $\"a\" \"b\"",
            "let s = \"a\" \"b\"",
            "? len(\"a\" \"b\")",
            "? [\"a\" \"b\"]",
        ] {
            assert!(
                matches!(
                    parse_error(source),
                    ParseError::AdjacentStringLiterals { .. }
                ),
                "{source:?}"
            );
        }
        assert_eq!(
            location_of("? \"a\"\n? \"b\" \"c\"\n"),
            Location { line: 2, column: 7 }
        );
    }

    #[test]
    fn type_before_a_name_is_an_error_at_the_name() {
        assert_eq!(
            location_of("type Pair = 3"),
            Location { line: 1, column: 6 }
        );
        for source in ["type Pair", "? type Pair", "let x = type Pair"] {
            assert!(
                matches!(parse_error(source), ParseError::TypeBeforeName { .. }),
                "{source:?}"
            );
        }
    }

    #[test]
    fn the_valid_neighbours_still_parse() {
        for source in ["? 1 < 2 and 2 < 3", "? \"a\" + \"b\"", "? type(3)"] {
            assert!(parse(source).is_ok(), "{source:?}");
        }
        // The neighbour of the chain stays one logical operator over two comparisons.
        let module = parse("? 1 < 2 and 2 < 3").unwrap();
        let StmtKind::Expr(expr) = &module.stmts[0].node else {
            panic!("expected the expression statement of the print shorthand");
        };
        let ExprKind::Call { args, .. } = &expr.node else {
            panic!("expected the call of `print`");
        };
        assert!(matches!(
            &args[0].node,
            ExprKind::BinOp { op: BinOp::And, .. }
        ));
    }
}

#[cfg(test)]
mod attribute_keyword_tests {
    use super::parse;

    #[test]
    fn repeat_keyword_is_allowed_as_a_member_name() {
        assert!(parse("result = \"value\".repeat(3)").is_ok());
    }

    #[test]
    fn repeat_remains_a_statement_keyword() {
        assert!(parse("repeat 2:\n    pass\n").is_ok());
    }
}

/// The slice of card AZ-0063: `xs[a:b]` and `xs[a:b:step]` beside the index.
#[cfg(test)]
mod slice_tests {
    use super::parse;
    use azro_ast::{Expr, ExprKind, Module, StmtKind};
    use azro_diagnostics::{AzroError, ParseError};

    /// The initializer of the first statement of the source, a `let`.
    fn initializer(module: &Module) -> &Expr {
        let StmtKind::Let { value, .. } = &module.stmts[0].node else {
            panic!("the first statement is not a `let`");
        };
        value
    }

    /// The text of the bound `which` (0 the start, 1 the end, 2 the step) of
    /// the slice that is the initializer, or `None` when the source omits it.
    fn bound(source: &str, which: usize) -> Option<String> {
        let module = parse_module(source);
        let value = initializer(&module);
        let ExprKind::Slice {
            object,
            start,
            end,
            step,
        } = &value.node
        else {
            panic!("{source:?} is not a slice");
        };
        assert_eq!(object.node, ExprKind::Name("xs".to_string()));
        [start, end, step][which]
            .as_ref()
            .map(|bound| source[bound.span.start..bound.span.end].to_string())
    }

    fn parse_module(source: &str) -> Module {
        parse(source).unwrap_or_else(|error| panic!("{source:?}: {error}"))
    }

    #[test]
    fn every_form_of_the_slice_is_a_slice_with_its_written_bounds() {
        for (source, start, end, step) in [
            ("let a = xs[1:3]", Some("1"), Some("3"), None),
            ("let a = xs[1:]", Some("1"), None, None),
            ("let a = xs[:3]", None, Some("3"), None),
            ("let a = xs[:]", None, None, None),
            ("let a = xs[1:3:2]", Some("1"), Some("3"), Some("2")),
            ("let a = xs[::2]", None, None, Some("2")),
            ("let a = xs[::-1]", None, None, Some("-1")),
            ("let a = xs[1::2]", Some("1"), None, Some("2")),
            ("let a = xs[::]", None, None, None),
            // A bound is a full expression.
            ("let a = xs[n - 1:]", Some("n - 1"), None, None),
        ] {
            assert_eq!(bound(source, 0).as_deref(), start, "{source}");
            assert_eq!(bound(source, 1).as_deref(), end, "{source}");
            assert_eq!(bound(source, 2).as_deref(), step, "{source}");
        }
    }

    #[test]
    fn the_span_of_a_slice_ends_with_its_closing_bracket() {
        for (source, expected) in [
            ("let a = xs[1:3]\nlet b = 1", "xs[1:3]"),
            ("let a = xs[:]\nlet b = 1", "xs[:]"),
            ("let a = xs[::-1]\nlet b = 1", "xs[::-1]"),
            ("let a = xs[1:2][0]\nlet b = 1", "xs[1:2][0]"),
            ("let a = f(xs[:])[0]\nlet b = 1", "f(xs[:])[0]"),
        ] {
            let module = parse_module(source);
            let value = initializer(&module);
            assert_eq!(&source[value.span.start..value.span.end], expected);
        }
        // A slice is a postfix step: the index of a slice and the slice of a
        // call nest as the index does.
        let call = parse_module("let a = f(xs[:])[0:2]");
        assert!(matches!(&initializer(&call).node, ExprKind::Slice { .. }));
        let index = parse_module("let a = xs[:][0]");
        let ExprKind::Index { object, .. } = &initializer(&index).node else {
            panic!("the index of a slice is an index");
        };
        assert!(matches!(&object.node, ExprKind::Slice { .. }));
    }

    #[test]
    fn an_index_stays_an_index() {
        let index = parse_module("let a = xs[0]");
        assert!(matches!(initializer(&index).node, ExprKind::Index { .. }));
        // A dict whose key is an index: the colon follows the bracket.
        assert!(parse("let a = {xs[0]: 1}").is_ok());
        assert!(parse("let a = {xs[0:2]: 1}").is_ok());
    }

    #[test]
    fn a_slice_is_not_an_assignment_target() {
        for source in [
            "xs[0:2] = [9]",
            "xs[:] = [9]",
            "xs[::2] = [9]",
            "xs[0:2] += 1",
            "xs[0:2] -= 1",
        ] {
            assert!(
                matches!(
                    parse(source),
                    Err(AzroError::Parse(ParseError::InvalidAssignTarget { .. }))
                ),
                "{source:?}"
            );
        }
    }

    #[test]
    fn a_malformed_slice_is_rejected() {
        for source in [
            "xs[1:2:3:4]",
            "xs[]",
            "xs[1 2]",
            "xs[1:2 3]",
            "xs[:1:2:3]",
            "xs[1:2:0",
        ] {
            assert!(parse(source).is_err(), "{source:?} must not parse");
        }
    }
}

#[cfg(test)]
mod regression_tests {
    use super::Parser;
    use crate::parse;
    use azro_ast::{ExprKind, StmtKind};
    use azro_lexer::{TokenKind, lex};

    #[test]
    fn empty_or_unterminated_token_streams_terminate_safely() {
        let mut parser = Parser::new(Vec::new(), "");
        assert!(parser.parse_module().unwrap().stmts.is_empty());

        let tokens = lex("pass")
            .unwrap()
            .into_iter()
            .filter(|token| !matches!(token.kind, TokenKind::Eof))
            .collect();
        let mut parser = Parser::new(tokens, "pass");
        assert_eq!(parser.parse_module().unwrap().stmts.len(), 1);
    }

    #[test]
    fn rejects_excessively_nested_indented_blocks() {
        let mut source = String::new();
        for depth in 0..300 {
            source.push_str(&" ".repeat(depth * 4));
            source.push_str("if true:\n");
        }
        source.push_str(&" ".repeat(300 * 4));
        source.push_str("pass\n");
        assert!(matches!(
            parse(&source),
            Err(azro_diagnostics::AzroError::Parse(
                azro_diagnostics::ParseError::NestingLimitExceeded { limit: 256, .. }
            ))
        ));
    }

    #[test]
    fn rejects_duplicate_and_out_of_order_call_arguments() {
        for source in ["f(x=1, x=2)", "f(x=1, 2)"] {
            assert!(parse(source).is_err(), "{source}");
        }
    }

    #[test]
    fn rejects_duplicate_and_required_after_default_parameters() {
        for source in [
            "fn f(a, a):\n    pass\n",
            "fn f(a=1, b):\n    pass\n",
            "x = (a, a) => a",
        ] {
            assert!(parse(source).is_err(), "{source}");
        }
    }

    #[test]
    fn break_in_nested_function_does_not_escape_outer_loop_context() {
        let source = "while true:\n    fn nested():\n        break\n";
        assert!(parse(source).is_err());
    }

    #[test]
    fn break_in_nested_class_does_not_escape_outer_loop_context() {
        let source = "while true:\n    class Nested:\n        break\n";
        assert!(parse(source).is_err());
    }

    #[test]
    fn pipeline_call_arguments_are_separated_from_the_callee() {
        let module = parse("result = 5 |> add(2, 3)").unwrap();
        let value = match &module.stmts[0].node {
            StmtKind::Let { value, .. } | StmtKind::Assign { value, .. } => value,
            _ => panic!("expected assignment statement"),
        };
        let ExprKind::Pipeline {
            callee, extra_args, ..
        } = &value.node
        else {
            panic!("expected pipeline expression");
        };
        assert!(matches!(callee.node, ExprKind::Name(ref name) if name == "add"));
        assert_eq!(extra_args.len(), 2);
    }

    /// AZ-0121, slice 2: a pipeline whose right side is a call (`f(y)`, `f()`)
    /// stores the callee with its own span, which ends before the parentheses,
    /// while a bare right side (`f`, `m.f`) is the callee with the span of the
    /// whole right side. The translation tells the two forms apart by that.
    #[test]
    fn the_pipeline_keeps_whether_its_right_side_is_a_call() {
        for (source, called, extra) in [
            ("r = 5 |> add(2)\n", true, 1),
            ("r = 5 |> add()\n", true, 0),
            ("r = 5 |> add\n", false, 0),
            ("r = 5 |> m.f\n", false, 0),
            ("r = 5 |> add(1) |> add(2)\n", true, 1),
        ] {
            let module = parse(source).expect("the source parses");
            let (StmtKind::Assign { value, .. } | StmtKind::Let { value, .. }) =
                &module.stmts[0].node
            else {
                panic!("expected an assignment statement");
            };
            let ExprKind::Pipeline {
                callee, extra_args, ..
            } = &value.node
            else {
                panic!("expected a pipeline expression");
            };
            assert_eq!(callee.span.end != value.span.end, called, "{source:?}");
            assert_eq!(extra_args.len(), extra, "{source:?}");
        }
    }
}

#[cfg(test)]
mod recursion_depth_tests {
    use super::parse;
    use azro_diagnostics::ParseError;

    #[test]
    fn rejects_deep_unary_prefixes_without_overflowing_the_stack() {
        let source = format!("value = {}1", "-".repeat(1024));
        assert!(matches!(
            parse(&source),
            Err(azro_diagnostics::AzroError::Parse(
                ParseError::ParserRecursionLimitExceeded { limit: 256, .. }
            ))
        ));
    }

    #[test]
    fn rejects_deep_not_prefixes_without_overflowing_the_stack() {
        let source = format!("value = {}true", "not ".repeat(1024));
        assert!(matches!(
            parse(&source),
            Err(azro_diagnostics::AzroError::Parse(
                ParseError::ParserRecursionLimitExceeded { limit: 256, .. }
            ))
        ));
    }

    #[test]
    fn rejects_deep_parenthesized_expressions_without_overflowing_the_stack() {
        let source = format!("value = {}1{}", "(".repeat(300), ")".repeat(300));
        assert!(matches!(
            parse(&source),
            Err(azro_diagnostics::AzroError::Parse(
                ParseError::ParserRecursionLimitExceeded { limit: 256, .. }
            ))
        ));
    }

    #[test]
    fn rejects_deep_generic_types_without_overflowing_the_stack() {
        let ty = format!("{}T{}", "T[".repeat(300), "]".repeat(300));
        let source = format!("fn f(value: {}):\n    pass\n", ty);
        assert!(matches!(
            parse(&source),
            Err(azro_diagnostics::AzroError::Parse(
                ParseError::ParserRecursionLimitExceeded { limit: 256, .. }
            ))
        ));
    }

    #[test]
    fn rejects_deep_conditional_expressions_without_overflowing_the_stack() {
        let source = format!("value = {}1", "1 if true else ".repeat(1024));
        assert!(matches!(
            parse(&source),
            Err(azro_diagnostics::AzroError::Parse(
                ParseError::ParserRecursionLimitExceeded { limit: 256, .. }
            ))
        ));
    }

    fn expect_recursion_limit(source: &str) {
        let outcome = parse(source)
            .map(|_| "ok".to_string())
            .unwrap_or_else(|e| e.to_string());
        assert!(
            matches!(
                parse(source),
                Err(azro_diagnostics::AzroError::Parse(
                    ParseError::ParserRecursionLimitExceeded { limit: 256, .. }
                ))
            ),
            "expected the recursion limit, got: {outcome}"
        );
    }

    fn nested_blocks(depth: usize) -> String {
        let mut source = String::new();
        for level in 0..depth {
            source.push_str(&" ".repeat(level * 4));
            source.push_str("if true:\n");
        }
        source.push_str(&" ".repeat(depth * 4));
        source.push_str("pass\n");
        source
    }

    /// Sources that sit at the recursion limit and must still parse.
    fn nesting_at_the_limit() -> Vec<String> {
        vec![
            format!("value = {}1{}", "(".repeat(255), ")".repeat(255)),
            format!("value = {}1", "-".repeat(255)),
            format!("value = 1{}", " ** 1".repeat(255)),
            format!("value = {}1{}", "[".repeat(255), "]".repeat(255)),
            format!("value = {}1{}", "{k: ".repeat(255), "}".repeat(255)),
            nested_blocks(255),
        ]
    }

    fn run_on_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(1024 * 1024)
            .spawn(f)
            .expect("could not spawn the test thread")
            .join()
            .expect("the test thread panicked")
    }

    #[test]
    fn rejects_operator_and_postfix_chains_longer_than_the_limit() {
        expect_recursion_limit(&format!("value = 1{}", " + 1".repeat(256)));
        expect_recursion_limit(&format!("value = 1{}", " ** 1".repeat(256)));
        expect_recursion_limit(&format!("value = 1{}", " |> f".repeat(256)));
        expect_recursion_limit(&format!("value = 1{}", " ?? 1".repeat(256)));
        // A comparison does not chain: the long chain of `<` stops at the second
        // operator with the error of the chained comparison, before any depth.
        assert!(matches!(
            parse(&format!("value = 1{}", " < 1".repeat(256))),
            Err(azro_diagnostics::AzroError::Parse(
                ParseError::ChainedComparison { .. }
            ))
        ));
        expect_recursion_limit(&format!("value = a{}", ".b".repeat(256)));
        expect_recursion_limit(&format!("value = a{}", "(1)".repeat(256)));
        expect_recursion_limit(&format!("value = a{}", "[b]".repeat(256)));
        // A slice is one postfix step, whatever it writes between its brackets.
        expect_recursion_limit(&format!("value = a{}", "[::]".repeat(256)));
        expect_recursion_limit(&format!("value = a{}", "[b:c:d]".repeat(256)));
        for source in [
            format!("value = 1{}", " + 1".repeat(255)),
            format!("value = a{}", ".b".repeat(255)),
            format!("value = a{}", "(1)".repeat(255)),
            format!("value = a{}", "[b]".repeat(255)),
            format!("value = a{}", "[::]".repeat(255)),
            format!("value = a{}", "[b:c:d]".repeat(255)),
        ] {
            assert!(parse(&source).is_ok(), "rejected: {}", &source[..20]);
        }
    }

    #[test]
    fn rejects_very_long_chains_without_building_a_deep_tree() {
        for chain in [" + 1", " |> f", " ?? 1"] {
            expect_recursion_limit(&format!("value = 1{}", chain.repeat(20000)));
        }
        for chain in [".b", "(1)", "[b]"] {
            expect_recursion_limit(&format!("value = a{}", chain.repeat(20000)));
        }
    }

    #[test]
    fn nesting_at_the_limit_parses_and_drops_on_a_one_mebibyte_stack() {
        run_on_small_stack(|| {
            for source in nesting_at_the_limit() {
                drop(parse(&source).unwrap_or_else(|e| panic!("rejected: {e}")));
            }
        });
    }

    #[test]
    fn nesting_past_the_limit_is_rejected_on_a_one_mebibyte_stack() {
        run_on_small_stack(|| {
            expect_recursion_limit(&format!("value = {}1{}", "(".repeat(300), ")".repeat(300)));
            expect_recursion_limit(&format!("value = {}1", "-".repeat(300)));
            expect_recursion_limit(&format!("value = {}1{}", "[".repeat(300), "]".repeat(300)));
            expect_recursion_limit(&format!(
                "value = {}1{}",
                "{k: ".repeat(300),
                "}".repeat(300)
            ));
            expect_recursion_limit(&format!("value = a{}", ".b".repeat(20000)));
            expect_recursion_limit(&format!("value = 1{}", " + 1".repeat(20000)));
            assert!(matches!(
                parse(&nested_blocks(300)),
                Err(azro_diagnostics::AzroError::Parse(
                    ParseError::NestingLimitExceeded { limit: 256, .. }
                ))
            ));
            for source in nesting_at_the_limit() {
                assert!(parse(&source).is_ok(), "rejected: {}", &source[..20]);
            }
        });
    }
}

/// The inclusive range literal `a..b` of card AZ-0064: its precedence, its
/// two operands and the error of a second `..`.
#[cfg(test)]
mod range_tests {
    use super::parse;
    use azro_ast::{ExprKind, StmtKind};
    use azro_diagnostics::ParseError;

    /// The initializer of the first statement, a `let`.
    fn initializer(source: &str) -> String {
        let module = parse(source).expect("the source parses");
        let StmtKind::Let { value, .. } = &module.stmts[0].node else {
            panic!("the first statement is not a `let`");
        };
        format!("{:?}", value.node)
    }

    #[test]
    fn the_range_sits_between_the_bit_or_and_the_comparisons() {
        // Tighter than the comparisons: `i in 1..n` is a membership in a list.
        assert!(initializer("let x = 1 in 1..3").starts_with("BinOp"));
        // Looser than the arithmetic: `1..n - 1` is `1..(n - 1)`.
        let source = initializer("let x = 1..n - 1");
        assert!(source.contains("Range"), "{source}");
        assert!(source.contains("BinOp"), "{source}");
        // The bounds are the two operands, left to right.
        assert!(initializer("let x = 1..5").starts_with("Range"), "{source}");
    }

    #[test]
    fn a_second_range_operator_is_an_error_at_its_position() {
        let error = parse("let x = 1..5..7").expect_err("the second `..` is refused");
        assert!(
            matches!(
                error,
                azro_diagnostics::AzroError::Parse(ParseError::UnexpectedToken { ref token, .. })
                    if token == "`..`"
            ),
            "{error:?}"
        );
    }

    #[test]
    fn a_range_is_not_an_assignment_target() {
        let error = parse("1..5 = [1]").expect_err("a range is not a target");
        assert!(
            error.to_string().contains("invalid assignment target"),
            "{error}"
        );
        let _ = ExprKind::Range {
            start: Box::new(azro_ast::Spanned::new(ExprKind::Int(1), Default::default())),
            end: Box::new(azro_ast::Spanned::new(ExprKind::Int(2), Default::default())),
        };
    }
}
