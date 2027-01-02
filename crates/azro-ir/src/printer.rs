//! The textual form of the Typed IR: the grammar of section 6.1 of
//! `docs/architecture/TYPED_IR.md` and its two listings.
//!
//! Every function prints one instruction per line, its blocks in order and the
//! location of every instruction. The printer reads the structures only, so
//! it is deterministic: equal structures print the same text.

use crate::{
    Block, ClassDesc, Function, Instruction, Label, Module, Op, Param, SlotDecl, Terminator,
    ValueId,
};

/// The column (from 0) at which the comment of a slot declaration starts, as
/// in listing 6.2.
const COMMENT_COLUMN: usize = 48;

/// Prints a module: the header comment with its name, its slot declarations
/// on the lines that follow, its classes (AZ-0158), then its functions, each
/// preceded by an empty line.
pub fn print_module(module: &Module) -> String {
    let mut text = format!("; Azro Typed IR, slice 0, module {}\n", module.name);
    for slot in &module.slots {
        text.push_str(&slot_decl(slot, "mod "));
        text.push('\n');
    }
    for class in &module.classes {
        text.push_str(&print_class(class));
        text.push('\n');
    }
    for function in &module.functions {
        text.push('\n');
        text.push_str(&print_function(function));
    }
    text
}

/// Prints a class (AZ-0158): `class @K(@Base): fields [f, ...], methods
/// [m = @f, ...]`, the base in parentheses when the class has one. A class
/// without a field or without a method writes the empty list.
pub fn print_class(class: &ClassDesc) -> String {
    let mut text = format!("class {}", class.name);
    if let Some(base) = &class.base {
        text.push_str(&format!("({base})"));
    }
    text.push_str(": fields [");
    text.push_str(&class.fields.join(", "));
    text.push_str("], methods [");
    let methods = class
        .methods
        .iter()
        .map(|(name, function)| format!("{name} = {function}"))
        .collect::<Vec<_>>()
        .join(", ");
    text.push_str(&methods);
    text.push(']');
    text
}

/// Prints a function: its header, its local slots and its blocks. A
/// declaration (AZ-0303) is its header alone: `fn @name(%p: T, ...) -> R`,
/// with its location when it has one, and no braces, since it has no slot
/// and no block (V17).
pub fn print_function(function: &Function) -> String {
    let mut text = format!(
        "fn {}({}) -> {}",
        function.name,
        params(&function.params),
        function.result
    );
    if let Some(loc) = &function.loc {
        text.push_str(&format!(" {loc}"));
    }
    if function.blocks.is_empty() && function.slots.is_empty() {
        text.push('\n');
        return text;
    }
    text.push_str(" {\n");
    for slot in &function.slots {
        text.push_str(&slot_decl(slot, ""));
        text.push('\n');
    }
    for (index, block) in function.blocks.iter().enumerate() {
        let block_params = if index == 0 {
            &function.params
        } else {
            &block.params
        };
        text.push_str(&block_text(&block.label, block_params, block));
    }
    text.push_str("}\n");
    text
}

/// Prints one block: its label line, its instructions and its terminator.
/// The label line carries the parameters of the block itself.
pub fn print_block(block: &Block) -> String {
    block_text(&block.label, &block.params, block)
}

/// Prints one instruction: one line, indented by two spaces and ended by a
/// newline, as it appears inside a block.
pub fn print_instruction(instruction: &Instruction) -> String {
    instruction_line(instruction)
}

/// Prints one terminator: one line, indented by two spaces and ended by a
/// newline, as it appears at the end of a block.
pub fn print_terminator(terminator: &Terminator) -> String {
    terminator_line(terminator)
}

fn block_text(label: &Label, block_params: &[Param], block: &Block) -> String {
    let mut text = format!("{}({}):\n", label, params(block_params));
    for instruction in &block.instrs {
        text.push_str(&instruction_line(instruction));
    }
    text.push_str(&terminator_line(&block.term));
    text
}

fn params(params: &[Param]) -> String {
    params
        .iter()
        .map(|param| format!("{}: {}", param.name, param.ty))
        .collect::<Vec<_>>()
        .join(", ")
}

fn slot_decl(slot: &SlotDecl, prefix: &str) -> String {
    let mut text = format!("{prefix}{} = slot dynamic", slot.name);
    if let Some(comment) = &slot.comment {
        let padding = COMMENT_COLUMN.saturating_sub(text.len()).max(1);
        text.push_str(&" ".repeat(padding));
        text.push_str("; ");
        text.push_str(comment);
    }
    text
}

fn instruction_line(instruction: &Instruction) -> String {
    let mut line = String::from("  ");
    if let Some(result) = &instruction.result {
        line.push_str(&format!("{result} = "));
    }
    line.push_str(&op_text(&instruction.op));
    if let Some(ty) = &instruction.ty {
        line.push_str(&format!(" -> {ty}"));
    }
    // The catch target of a call follows its result type (AZ-0157).
    if let Op::Call {
        catch: Some(catch), ..
    } = &instruction.op
    {
        line.push_str(&format!(" catch {catch}"));
    }
    line.push_str(&format!(" {}\n", instruction.loc));
    line
}

fn op_text(op: &Op) -> String {
    match op {
        Op::ConstInt(value) => format!("const.int {value}"),
        Op::ConstFloat(value) => format!("const.float {}", float_literal(*value)),
        Op::ConstBool(value) => format!("const.bool {value}"),
        Op::ConstStr(value) => format!("const.str {}", string_literal(value)),
        Op::ConstNone => "const.none".to_owned(),
        Op::Box { operand } => format!("box {operand}"),
        Op::Unbox { operand } => format!("unbox {operand}"),
        Op::KindTest { operand, kind } => format!("kind.test {operand}, {kind}"),
        Op::StoreBox { slot, operand } => format!("store.box {slot}, {operand}"),
        Op::LoadGlobal { slot } => format!("load.global {slot}"),
        Op::LoadLocal {
            slot,
            name,
            module_slot,
        } => match module_slot {
            Some(module_slot) => format!(
                "load.local {slot}, {}, [{module_slot}]",
                string_literal(name)
            ),
            None => format!("load.local {slot}, {}", string_literal(name)),
        },
        Op::Truthy { operand } => format!("truthy {operand}"),
        Op::DynTruthy { operand } => format!("dyn.truthy {operand}"),
        Op::Unary { op, operand } => format!("{op} {operand}"),
        Op::Binary { op, lhs, rhs } => format!("{op} {lhs}, {rhs}"),
        Op::Call { callee, args, .. } => format!("call {callee}({})", values(args)),
        Op::DynCall {
            callee,
            args,
            kwargs,
        } => {
            let mut text = format!("dyn.call {callee}, [{}]", values(args));
            if !kwargs.is_empty() {
                let kwargs = kwargs
                    .iter()
                    .map(|kwarg| format!("{} = {}", kwarg.name, kwarg.value))
                    .collect::<Vec<_>>()
                    .join(", ");
                text.push_str(&format!(", [{kwargs}]"));
            }
            text
        }
        Op::Print { operand } => format!("print {operand}"),
        Op::DynBinop { op, lhs, rhs } => format!("dyn.binop {op} {lhs}, {rhs}"),
        Op::DynUnop { op, operand } => format!("dyn.unop {op} {operand}"),
        Op::MemBlockAlloc { value, align } => format!("mem.block.alloc {value}, align {align}"),
        Op::MemBlockBorrow { owner } => format!("mem.block.borrow {owner}"),
        Op::MemBlockRead { pointer } => format!("mem.block.read {pointer}"),
        Op::MemBlockRelease { owner } => format!("mem.block.release {owner}"),
        Op::ListNew { elements } => format!("list.new [{}]", values(elements)),
        Op::TupleNew { elements } => format!("tuple.new [{}]", values(elements)),
        Op::ListLen { list } => format!("list.len {list}"),
        Op::ListGet { list, index } => format!("list.get {list}, {index}"),
        Op::ListSet { list, index, value } => {
            format!("list.set {list}, {index}, {value}")
        }
        Op::ListAppend { list, value } => format!("list.append {list}, {value}"),
        Op::DictNew { keys, values: vals } => {
            format!("dict.new [{}], [{}]", values(keys), values(vals))
        }
        Op::DictLen { dict } => format!("dict.len {dict}"),
        Op::DictGet { dict, key } => format!("dict.get {dict}, {key}"),
        Op::DictSet { dict, key, value } => format!("dict.set {dict}, {key}, {value}"),
        Op::DictHas { dict, key } => format!("dict.has {dict}, {key}"),
        Op::FnRef { callee } => format!("fn.ref {callee}"),
        Op::ListMap { list, callback } => format!("list.map {list}, {callback}"),
        Op::ListFilter { list, callback } => format!("list.filter {list}, {callback}"),
        Op::FnClosure { callee, captured } => {
            format!("fn.closure {callee}, [{}]", values(captured))
        }
        Op::ClosureGet { env, index } => format!("closure.get {env}, {index}"),
        Op::ClassNew { class, base } => match base {
            Some(base) => format!("class.new {class}, [{base}]"),
            None => format!("class.new {class}"),
        },
        Op::InstanceNew { class, args } => format!("instance.new {class}, [{}]", values(args)),
        Op::InstanceGet { instance, name } => {
            format!("instance.get {instance}, {}", string_literal(name))
        }
        Op::InstanceSet {
            instance,
            name,
            value,
        } => {
            format!("instance.set {instance}, {}, {value}", string_literal(name))
        }
        Op::InstanceCall {
            instance,
            name,
            args,
        } => format!(
            "instance.call {instance}, {}, [{}]",
            string_literal(name),
            values(args)
        ),
        Op::ErrTake => "err.take".to_owned(),
        Op::ErrCode => "err.code".to_owned(),
        Op::ValueText { operand } => format!("value.text {operand}"),
        Op::StrGet { string, index } => format!("str.get {string}, {index}"),
        Op::StrSlice {
            string,
            start,
            stop,
            step,
        } => {
            format!("str.slice {string}, {start}, {stop}, {step}")
        }
        Op::StrLen { string } => format!("str.len {string}"),
        Op::StrRepeat { string, count } => format!("str.repeat {string}, {count}"),
        Op::StrUpper { string } => format!("str.upper {string}"),
        Op::StrSplit { string, separator } => {
            format!("str.split {string}, {separator}")
        }
        Op::StrFind { string, needle } => format!("str.find {string}, {needle}"),
        Op::StrOrd { string } => format!("str.ord {string}"),
        Op::IntChr { operand } => format!("int.chr {operand}"),
        Op::IntHex { operand } => format!("int.hex {operand}"),
        Op::DictKeys { dict } => format!("dict.keys {dict}"),
        Op::TypeName { operand } => format!("type.name {operand}"),
        Op::StrParseInt { operand } => format!("str.parse_int {operand}"),
        Op::StrParseFloat { operand } => format!("str.parse_float {operand}"),
    }
}

fn terminator_line(terminator: &Terminator) -> String {
    let mut line = String::from("  ");
    let loc = match terminator {
        Terminator::Jump { target, args, loc } => {
            line.push_str("jump ");
            line.push_str(&edge(target, args));
            loc
        }
        Terminator::Br {
            cond,
            then_edge,
            else_edge,
            loc,
        } => {
            line.push_str(&format!(
                "br {cond}, {}, {}",
                edge(&then_edge.target, &then_edge.args),
                edge(&else_edge.target, &else_edge.args)
            ));
            loc
        }
        Terminator::Ret { value, loc } => {
            match value {
                Some(value) => line.push_str(&format!("ret {value}")),
                None => line.push_str("ret"),
            }
            loc
        }
        Terminator::Raise { code, loc } => {
            line.push_str(&format!("raise {code} => err()"));
            loc
        }
        Terminator::RaiseType { op, lhs, rhs, loc } => {
            match rhs {
                Some(rhs) => line.push_str(&format!("raise.type {op} {lhs}, {rhs} => err()")),
                None => line.push_str(&format!("raise.type {op} {lhs} => err()")),
            }
            loc
        }
        Terminator::RaiseUndefined { name, loc } => {
            line.push_str(&format!(
                "raise.undefined {} => err()",
                string_literal(name)
            ));
            loc
        }
        Terminator::RaiseErr { code, text, loc } => {
            line.push_str(&format!("raise.err {code}, {text} => err()"));
            loc
        }
        Terminator::RaiseValue { value, loc } => {
            line.push_str(&format!("raise.value {value} => err()"));
            loc
        }
        Terminator::RetErr => {
            line.push_str("ret_err\n");
            return line;
        }
    };
    line.push_str(&format!(" {loc}\n"));
    line
}

fn edge(label: &Label, args: &[ValueId]) -> String {
    format!("{label}({})", values(args))
}

fn values(values: &[ValueId]) -> String {
    values
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ")
}

/// The text of a float constant: `nan`, `inf` or `-inf`; otherwise the
/// shortest decimal that reads back as the same value, with a fraction digit
/// when the value is whole (`1.0`, `2.5`, `1e300`).
fn float_literal(value: f64) -> String {
    if value.is_nan() {
        "nan".to_owned()
    } else if value.is_infinite() {
        if value.is_sign_negative() {
            "-inf".to_owned()
        } else {
            "inf".to_owned()
        }
    } else {
        format!("{value:?}")
    }
}

/// The text of a string constant between double quotes. `"` and `\` are
/// written `\"` and `\\`, the line and tabulation breaks `\n`, `\r` and `\t`,
/// and every other control character `\u{..}`, so that a constant never
/// breaks its line.
fn string_literal(value: &str) -> String {
    let mut text = String::with_capacity(value.len() + 2);
    text.push('"');
    for character in value.chars() {
        match character {
            '"' => text.push_str("\\\""),
            '\\' => text.push_str("\\\\"),
            '\n' => text.push_str("\\n"),
            '\r' => text.push_str("\\r"),
            '\t' => text.push_str("\\t"),
            character if character.is_control() => {
                text.push_str(&format!("\\u{{{:x}}}", u32::from(character)))
            }
            character => text.push(character),
        }
    }
    text.push('"');
    text
}
