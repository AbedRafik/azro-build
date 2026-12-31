//! A run-time error with a text of its own (AZ-0155): `raise.err %c, %e`,
//! the code an `int` constant and the text a string box, restored through
//! R43 `azro_err_restore`, then the error edge. R8 prints `error: <text>`
//! with the status 1, so the text carries its kind (`value error: <detail>`),
//! the spelling of R44. A static text is the box of a `const.str`
//! ([`Builder::static_text`]); a text spelled at run time is a built string,
//! as the text of a `catch` is. The open block ends with the raise; the
//! caller opens the block that follows, or leaves the path dead.

use azro_ast::Span;
use azro_ir::{Op, Terminator, ValueId};

use super::Builder;

/// The code `AZ_ERR_VALUE` of `RUNTIME_ABI.md` (6.1): 9, `value error:
/// <detail>`.
pub(super) const VALUE_ERROR: i64 = 9;

impl<'a> Builder<'a> {
    /// Ends the open block with `raise.err` of `code` and the string box
    /// `text`, at `span`. The function is raising: the `err` block ends it.
    pub(super) fn raise_err_text(&mut self, code: i64, text: ValueId, span: Span) {
        let code = self.compute("k", Op::ConstInt(code), span);
        self.raising = true;
        self.terminate(Terminator::RaiseErr {
            code,
            text,
            loc: self.lines.loc(span.start),
        });
    }

    /// The string box of a static `text`: `const.str`, then its box
    /// (`AZVK_STR_STATIC`), which R43 reads as it reads a managed string.
    pub(super) fn static_text(&mut self, text: &str, span: Span) -> ValueId {
        let literal = self.compute("k", Op::ConstStr(text.to_owned()), span);
        self.boxed(&literal, span)
    }
}

#[cfg(test)]
mod tests {
    use super::VALUE_ERROR;

    #[test]
    fn the_code_of_a_value_error_is_9() {
        assert_eq!(VALUE_ERROR, 9);
    }
}
