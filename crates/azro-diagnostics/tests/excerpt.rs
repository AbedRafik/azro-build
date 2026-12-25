//! `source_excerpt`: the line of a location and a caret under its span.

use azro_diagnostics::{Location, source_excerpt};

fn at(line: usize, column: usize) -> Location {
    Location { line, column }
}

#[test]
fn the_first_line() {
    let source = "let x = 1\nlet y = 2\n";
    // `x` is the fifth character.
    assert_eq!(source_excerpt(source, at(1, 5), 1), "let x = 1\n    ^");
    // A span of three characters: `x =`.
    assert_eq!(source_excerpt(source, at(1, 5), 3), "let x = 1\n    ^^^");
}

#[test]
fn a_middle_line() {
    let source = "fn inc(x: int) -> int\n    requires x < 1000\n    x + 1\n";
    // The clause `requires`: line 2, column 5, eight characters. The first
    // line of the excerpt is that line only, with its indentation.
    assert_eq!(
        source_excerpt(source, at(2, 5), 8),
        "    requires x < 1000\n    ^^^^^^^^"
    );
    // A span that runs past the end of its line stops at the last character.
    assert_eq!(source_excerpt(source, at(3, 7), 9), "    x + 1\n      ^^^");
    // A source without a final line feed has the same lines.
    assert_eq!(source_excerpt("a\nb", at(2, 1), 1), "b\n^");
}

#[test]
fn a_tab_before_the_column() {
    // `foo` is the second character of the line and starts at the ninth
    // column of the terminal: the tab fills eight columns.
    assert_eq!(
        source_excerpt("if x:\n\tfoo(x)\n", at(2, 2), 3),
        "        foo(x)\n        ^^^"
    );
    // A tab in the middle of a line ends at the next multiple of eight: `b`
    // is the third character and the ninth column.
    assert_eq!(
        source_excerpt("a\tb\n", at(1, 3), 1),
        "a       b\n        ^"
    );
}

#[test]
fn a_multibyte_character_before_the_column() {
    // `é` takes two bytes and one column: the column is counted in
    // characters, as `offset_to_location` counts it.
    assert_eq!(source_excerpt("é = 1 $\n", at(1, 7), 1), "é = 1 $\n      ^");
    // A character of three bytes counts as one column as well.
    assert_eq!(source_excerpt("猫x = 1\n", at(1, 3), 2), "猫x = 1\n  ^^");
}

#[test]
fn a_location_past_the_end() {
    // A line past the end of the source: nothing.
    assert_eq!(source_excerpt("a\nb\n", at(3, 1), 1), "");
    assert_eq!(source_excerpt("a\nb\n", at(usize::MAX, 1), 1), "");
    assert_eq!(source_excerpt("", at(1, 1), 1), "");
    // A column past the end of its line: one caret after the last character,
    // whatever the length of the span: `abc` fills three columns, the caret
    // is the fourth.
    assert_eq!(source_excerpt("abc\n", at(1, 9), 3), "abc\n   ^");
    assert_eq!(source_excerpt("abc\n", at(1, 4), 3), "abc\n   ^");
    assert_eq!(source_excerpt("\n\n", at(2, 1), 4), "\n^");
}

#[test]
fn a_line_and_a_column_numbered_zero_mean_the_first() {
    assert_eq!(source_excerpt("abc", Location::default(), 1), "abc\n^");
}

#[test]
fn a_control_character_is_not_written() {
    // The escape byte is dropped; the characters after it stay, and the
    // caret counts them as the reader sees them.
    assert_eq!(source_excerpt("a\x1b[0mb c\n", at(1, 3), 1), "a[0mb c\n ^");
    assert_eq!(source_excerpt("a\r\nb\n", at(2, 1), 1), "b\n^");
}
