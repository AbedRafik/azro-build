//! The AST of a file that uses none of the constructs of the card AZ-0088 is
//! the AST the parser produced before the card: the regression test of the change.

use azro_parser::parse;

pub const SRC: &str = r#"# a file without the constructs of card AZ-0088
import math as m
from strings import upper as up

let mem = 1
let requires = 2
let ensures = 3
let unsafe = 4
let explicit = 5
let contract = 6
let verify = 7
let result = 8
let all = 9
let typed: int = 10
let [a, b] = [1, 2]
let {k1, k2: alias} = d
export typed
? "hello"
? $"x is $typed and $m.pi"
? -typed
? not typed
? ~typed
? typed ** 2
? typed + mem * 2 - 1
? typed / 2 // 3 % 4
? typed < 3 and typed > 0 or not false
? typed == 1
? typed != 2
? typed in [1, 2]
? typed not in [3]
? typed is null
? typed is not null
? typed & 1 | 2 ^ 3
? typed << 1 >> 2
? typed if mem else ensures
? typed |> double |> add(1)
? typed ?? mem
? await go(1)
? (1, 2, 3)
? ()
? {"k": 1}
? {"k": 1}["k"]
? [1, 2][0]
? m.pi
? f(1, x=2)
? lambda x, y: x + y
? x => x * 2
? (a, b) => a + b
? type(3)
? true
? null
? 1.5
? .5
? 2e3
? 1_000
typed = mem
typed += 1
typed -= 1
typed *= 2
typed /= 2
typed %= 3
m.pi
f()
obj.field = 1
obj.field.sub = 2
lst[0] = 1
lst[0][1] = 2
[a, b] = [3, 4]
{k: v} = d
pass
if typed:
    pass
    if typed:
        pass
elif mem:
    pass
else:
    pass
unless typed:
    pass
else:
    pass
while false:
    break
    continue
until true:
    break
for item in [1, 2]:
    pass
repeat 2:
    pass
match typed:
    1:
        pass
    _:
        pass
    else:
        pass
try:
    raise "error"
catch err:
    pass
finally:
    pass
try:
    pass
catch:
    pass
class Point(Base):
    let x = 0
    fn init(x: int) -> int?:
        return x
    fn get(self):
        self.x
    async fn run():
        await go(1)
fn plain(a, b: int, c=3, d: list[int] = []) -> int?:
    let local = a + b
    local
async fn go(x):
    await x
fn no_ret():
    pass
fn implicit():
    1
fn with_ternary():
    return 1 if true else 2
fn nested_outer():
    fn inner():
        return 1
    inner()
fn uses_named_words(requires, ensures, mem, unsafe):
    requires(ensures)
    unsafe.contract(mem)
    mem.explicit(requires)
    requires - 1
    ensures[0]
    return requires
fn requires(x):
    x
fn mem():
    pass
fn ensures():
    pass
fn unsafe():
    pass
fn contract():
    pass
fn explicit():
    pass
fn verify():
    pass
fn result():
    pass
fn all():
    pass
fn memory():
    pass
"#;

/// The AST of the same file, produced by the parser before the card AZ-0088
/// added its fields (a capture of `format!("{:?}", parse(SRC))` kept verbatim).
const BEFORE: &str = include_str!("data/ast_before_az0088.txt");

/// The text of the AST before the function `uses_named_words`, and the text
/// from the function that follows it, `requires`, to the end.
fn around_uses_named_words(debug: &str) -> (&str, &str) {
    const CHANGED: &str = "FnDef(FnDef { name: \"uses_named_words\"";
    const NEXT: &str = "FnDef(FnDef { name: \"requires\"";
    let start = debug
        .find(CHANGED)
        .expect("the AST holds the function `uses_named_words`");
    let end = debug
        .find(NEXT)
        .expect("the AST holds the function `requires`");
    (&debug[..start], &debug[end..])
}

/// Rewrites the capture with the AST of `SRC` (card AZ-0098), for
/// `AZRO_REGENERATE_AST_CAPTURE=1 cargo test -p azro-parser --test ast_unchanged`.
/// The text of the function `uses_named_words` is kept as it is: its AST
/// changed with the card AZ-0097, and the test checks that function apart.
fn rewrite_capture(after: &str) -> std::io::Result<()> {
    let capture = BEFORE.trim_end();
    let (after_prefix, after_suffix) = around_uses_named_words(after);
    let (before_prefix, before_suffix) = around_uses_named_words(capture);
    let kept = &capture[before_prefix.len()..capture.len() - before_suffix.len()];
    std::fs::write(
        "tests/data/ast_before_az0088.txt",
        format!("{after_prefix}{kept}{after_suffix}\n"),
    )
}

#[test]
fn the_ast_of_a_file_without_the_constructs_of_the_card_is_unchanged() {
    let module = parse(SRC).expect("the file parses");
    let after = format!("{module:?}");
    // The only differences are the fields the cards add to the module, to
    // every function and to every arm of a `match`, and they are empty for
    // this file.
    let without_the_new_fields = after
        .replace(", mem_explicit: None, contracts: []", "")
        .replace(", verify: None, mem_explicit_blocks: []", "")
        // AZ-0217 adds the guard of an arm of a `match`; the arms of this
        // file have none.
        .replace(", guard: None", "");
    // The capture is rewritten on demand (card AZ-0098); the comparison below
    // reads the text compiled into the test, until the next build.
    if std::env::var_os("AZRO_REGENERATE_AST_CAPTURE").is_some() {
        rewrite_capture(&without_the_new_fields).expect("the capture is rewritten");
    }
    // Card AZ-0097 changes one function of this file by design: a clause takes
    // any expression of the language, so in the body of `uses_named_words`
    // `requires(ensures)`, `requires - 1` and `ensures[0]` are now clauses,
    // where the capture holds them as three statements of the body. The AST is
    // compared around that function, and the function is checked itself.
    let (before_prefix, before_suffix) = around_uses_named_words(BEFORE.trim_end());
    let (after_prefix, after_suffix) = around_uses_named_words(&without_the_new_fields);
    assert_eq!(after_prefix, before_prefix);
    assert_eq!(after_suffix, before_suffix);

    let changed = module
        .functions()
        .into_iter()
        .find(|function| function.def.name == "uses_named_words")
        .expect("the function `uses_named_words`");
    let def = changed.def;
    assert_eq!(
        def.contracts
            .iter()
            .map(|clause| clause.kind)
            .collect::<Vec<_>>(),
        [
            azro_ast::ContractKind::Requires,
            azro_ast::ContractKind::Requires,
            azro_ast::ContractKind::Ensures,
        ]
    );
    assert_eq!(
        def.contracts[0].expr.node,
        azro_ast::ExprKind::Name("ensures".to_string())
    );
    assert!(matches!(
        &def.contracts[1].expr.node,
        azro_ast::ExprKind::UnaryOp {
            op: azro_ast::UnaryOp::Neg,
            operand
        } if operand.node == azro_ast::ExprKind::Int(1)
    ));
    assert!(matches!(
        &def.contracts[2].expr.node,
        azro_ast::ExprKind::List(items) if items.len() == 1 && items[0].node == azro_ast::ExprKind::Int(0)
    ));
    // The three other lines of the body are statements, as in the capture.
    assert_eq!(def.body.len(), 3);
    assert!(matches!(def.body[0].node, azro_ast::StmtKind::Expr(_)));
    assert!(matches!(def.body[1].node, azro_ast::StmtKind::Expr(_)));
    assert!(matches!(
        def.body[2].node,
        azro_ast::StmtKind::Return(Some(_))
    ));
}

#[test]
fn the_capture_holds_the_ast_of_every_statement_and_a_function() {
    // The comparison above is void if the capture is not the AST of this file.
    assert!(BEFORE.starts_with("Module { stmts: [Spanned { node: Import {"));
    assert!(BEFORE.trim_end().ends_with("}] }"));
    assert!(BEFORE.contains("FnDef(FnDef { name: \"uses_named_words\""));
    assert!(BEFORE.contains("Call { callee: Spanned { node: Name(\"requires\")"));
}
