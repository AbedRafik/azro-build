//! The positions: the spans of the AST are byte offsets in the source text;
//! the positions of the Typed IR and of the ownership facts are a line and a
//! column, both numbered from 1.

use azro_ir::SourceLoc;
use azro_ownership::Position;

/// The lines of one source text.
#[derive(Debug, Clone)]
pub struct Lines {
    source: String,
    /// The byte offset of the first byte of every line.
    starts: Vec<usize>,
}

impl Lines {
    /// Indexes the lines of `source`.
    pub fn new(source: &str) -> Self {
        let mut starts = vec![0];
        starts.extend(
            source
                .bytes()
                .enumerate()
                .filter_map(|(offset, byte)| (byte == b'\n').then_some(offset + 1)),
        );
        Self {
            source: source.to_owned(),
            starts,
        }
    }

    /// The line and the column (both from 1) of the byte `offset`. An offset
    /// past the end of the text is the end of the text, and one inside a
    /// character of several bytes is the start of that character: a span of
    /// the tokens a caller hands the parser may name any byte (AZ-0163).
    pub fn line_column(&self, offset: usize) -> (usize, usize) {
        let mut offset = offset.min(self.source.len());
        while !self.source.is_char_boundary(offset) {
            offset -= 1;
        }
        let line = self.starts.partition_point(|&start| start <= offset) - 1;
        let column = self.source[self.starts[line]..offset].chars().count();
        (line + 1, column + 1)
    }

    /// The position of the IR for the byte `offset`.
    pub fn loc(&self, offset: usize) -> SourceLoc {
        let (line, column) = self.line_column(offset);
        SourceLoc::new(line as u32, column as u32)
    }

    /// The position of the ownership facts for the byte `offset`.
    pub fn position(&self, offset: usize) -> Position {
        let (line, column) = self.line_column(offset);
        Position::new(line, column)
    }

    /// The byte `offset` of a line and a column (both from 1), the inverse of
    /// [`Self::line_column`]: the position of an ownership diagnostic names
    /// the byte it is at. A line past the last one is the end of the text.
    pub fn offset(&self, line: usize, column: usize) -> usize {
        let Some(&start) = self.starts.get(line.saturating_sub(1)) else {
            return self.source.len();
        };
        let line_end = self
            .starts
            .get(line)
            .map_or(self.source.len(), |&next| next);
        let wanted = column.saturating_sub(1);
        self.source[start..line_end]
            .char_indices()
            .nth(wanted)
            .map_or(line_end, |(offset, _)| start + offset)
    }
}

#[cfg(test)]
mod tests {
    use super::Lines;

    #[test]
    fn line_and_column_count_from_one() {
        let lines = Lines::new("fn f(x: int) -> int\n    return x\n");
        assert_eq!(lines.line_column(0), (1, 1));
        assert_eq!(lines.line_column(19), (1, 20));
        assert_eq!(lines.line_column(20), (2, 1));
        assert_eq!(lines.line_column(24), (2, 5));
        assert_eq!(lines.line_column(10_000), (3, 1));
    }

    /// An offset inside a character of several bytes is the start of that
    /// character, never a panic: the reduced case of the token soup of the
    /// fuzz target of the front end (AZ-0163).
    #[test]
    fn an_offset_inside_a_character_is_the_start_of_the_character() {
        let lines = Lines::new("a\u{301}b\n\u{fb01}c\n");
        // U+0301 occupies the bytes 1 and 2; U+FB01 the bytes 5 to 8.
        assert_eq!(lines.line_column(2), (1, 2));
        assert_eq!(lines.line_column(6), (2, 1));
        assert_eq!(lines.line_column(7), (2, 1));
        assert_eq!(lines.line_column(8), (2, 2));
        assert_eq!(lines.line_column(1_000), (3, 1));
    }

    /// The inverse of `line_column`, also on a line that holds a character
    /// of several bytes (the column counts characters). A position is always
    /// at a character boundary: the start of a token or the end of a span.
    #[test]
    fn the_offset_of_a_position_is_the_inverse() {
        let text = "fn f() -> int:\n    ? \"héllo\"\n";
        let lines = Lines::new(text);
        let mut offset = 0;
        for character in text.chars() {
            let (line, column) = lines.line_column(offset);
            assert_eq!(lines.offset(line, column), offset, "{offset}");
            offset += character.len_utf8();
        }
        let (line, column) = lines.line_column(text.len());
        assert_eq!(lines.offset(line, column), text.len());
        assert_eq!(lines.offset(99, 1), text.len());
    }
}
