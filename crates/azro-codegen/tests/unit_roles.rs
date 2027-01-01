//! The linkage of the units of a program (AZ-0305; the design of the
//! multi-file build, its section 4: R-V1, R-V2 and R-V5). The lowering needs
//! the `llvm23-1` feature; the unit of the tests and its golden textual form
//! need nothing.
//!
//! The object of a unit exposes exactly what another unit may call, and
//! nothing else has external linkage:
//!
//! - the entry unit defines its module body as `azro_program_main`; a unit
//!   that is not the entry defines its body under the mangling of `module`
//!   in its own module (R-V5);
//! - a definition the unit exports has external linkage under its mangled
//!   name, and so has its dynamic entry when one is generated (R-V2); a
//!   definition the unit does not export, and its dynamic entry, stay
//!   internal (R-V1);
//! - a declaration (AZ-0303) is an external declaration, whatever the role.
//!
//! The unit of the tests is built by hand. Its textual form is pinned by a
//! golden test that runs in both configurations, so that a change of the
//! fixtures cannot move an assertion on a linkage unnoticed; the same module
//! feeds the lowering. A module lowered without a role lowers as the entry
//! unit: the tests of the lowered text that predate the role (`declarations.rs`,
//! `lowering.rs`) are the proof that its text changed by no byte.

mod common;

use azro_ir::printer::print_module;
use azro_ir::verify::verify_module;
use azro_ir::{FnName, Function, Instruction, Module as IrModule, Op, SourceLoc, Type, ValueId};
use common::FnBuilder;

/// The name of the unit of the tests in its Typed IR.
const UNIT: &str = "b";

/// The name of the module body of a unit in its Typed IR
/// (`azro_verify_pipeline::MODULE_BODY`).
const BODY: &str = "module";

/// The textual form of the unit of the tests, as the printer writes it.
const GOLDEN: &str = concat!(
    "; Azro Typed IR, slice 0, module b\n",
    "\n",
    "fn @f(%x: int) -> int @1:1 {\n",
    "entry(%x: int):\n",
    "  ret %x @1:1\n",
    "}\n",
    "\n",
    "fn @g() -> int @1:1 {\n",
    "entry():\n",
    "  %1 = const.int 7 @1:1\n",
    "  ret %1 @1:1\n",
    "}\n",
    "\n",
    "fn @module() -> none @1:1 {\n",
    "entry():\n",
    "  %1 = fn.ref @f -> function @1:1\n",
    "  %2 = fn.ref @g -> function @1:1\n",
    "  ret @1:1\n",
    "}\n",
);

/// `%<result> = fn.ref @<callee> -> function`: the function value of the
/// definition `callee`, which gives it a dynamic entry (4.1).
fn reference(result: u32, callee: &str) -> Instruction {
    Instruction {
        result: Some(ValueId::new(result.to_string())),
        ty: Some(Type::Function),
        op: Op::FnRef {
            callee: FnName::from(callee.to_owned()),
        },
        loc: SourceLoc::new(1, 1),
    }
}

/// `fn @f(%x: int) -> int`, which returns `x`: a definition of the unit.
fn f() -> Function {
    let mut f = FnBuilder::new("f", &[("x", Type::Int)], Type::Int);
    let x = ValueId::new("x".to_owned());
    f.ret(Some(&x));
    f.finish()
}

/// `fn @g() -> int`, which returns `7`: a definition of the unit.
fn g() -> Function {
    let mut g = FnBuilder::new("g", &[], Type::Int);
    let seven = g.cint(7);
    g.ret(Some(&seven));
    g.finish()
}

/// The module body of the unit: the function value of each definition
/// `references` names, then `ret`. The body has no depth bracket (6.5).
fn body(references: &[&str]) -> Function {
    let mut body = FnBuilder::new(BODY, &[], Type::None);
    body.ret(None);
    let mut body = body.finish();
    body.blocks[0].instrs = references
        .iter()
        .enumerate()
        .map(|(index, callee)| {
            reference(u32::try_from(index).expect("a few references") + 1, callee)
        })
        .collect();
    body
}

/// The unit `b`: `@f`, `@g` and a module body that takes the function value
/// of each, which the structural verifier admits.
fn unit() -> IrModule {
    let ir = common::module(UNIT, vec![f(), g(), body(&["f", "g"])]);
    verify(&ir);
    ir
}

fn verify(ir: &IrModule) {
    verify_module(ir).unwrap_or_else(|error| panic!("the unit does not verify: {error}"));
}

#[test]
fn the_unit_of_the_tests_prints_as_its_golden_textual_form() {
    assert_eq!(print_module(&unit()), GOLDEN);
}

#[cfg(feature = "llvm23-1")]
mod lowered {
    use std::collections::BTreeMap;
    use std::sync::Mutex;

    use azro_codegen::abi;
    use azro_codegen::lower::{UnitRole, lower_module, lower_module_with_role};
    use inkwell::context::Context;

    use super::{BODY, UNIT, body, common, f, g, unit, verify};
    use azro_ir::{FnName, Function, Module as IrModule};

    /// LLVM's target initialisation is not a per-context service: the tests
    /// of this binary take this lock so that they do not initialise it
    /// concurrently.
    static LLVM: Mutex<()> = Mutex::new(());

    fn lock() -> std::sync::MutexGuard<'static, ()> {
        LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// A unit that is not the entry of the program, which exports the
    /// definitions that `exports` name.
    fn imported(exports: &[&str]) -> UnitRole {
        UnitRole {
            entry: false,
            exports: exports.iter().map(|name| (*name).to_owned()).collect(),
        }
    }

    /// The unit `b` with `functions` in place of its own, which verifies.
    fn unit_of(functions: Vec<Function>) -> IrModule {
        let ir = common::module(UNIT, functions);
        verify(&ir);
        ir
    }

    /// The text of the LLVM module `ir` lowers to as a unit of a program
    /// with `role`, which the LLVM verifier accepts.
    fn lowered(ir: &IrModule, role: &UnitRole) -> String {
        let context = Context::create();
        let lowered = lower_module_with_role(&context, ir, &BTreeMap::new(), role)
            .unwrap_or_else(|error| panic!("{error}"));
        lowered.verify().unwrap_or_else(|message| {
            panic!(
                "the LLVM verifier rejected the lowered module: {}",
                message.to_string()
            )
        });
        lowered.print_to_string().to_string()
    }

    /// The symbol of the definition `function` of the unit `b`.
    fn mangled(function: &str) -> String {
        abi::mangle_function(UNIT, function)
    }

    /// The symbol of the dynamic entry of the definition `function` of the
    /// unit `b`: the mangling of `azro_fn_...` under the prefix `azro_dy_`.
    fn entry_of(function: &str) -> String {
        format!(
            "azro_dy_{}_{}_{}_{}",
            UNIT.len(),
            UNIT,
            function.len(),
            function
        )
    }

    /// The symbol under which a unit with `role` defines its module body.
    fn body_of(role: &UnitRole) -> String {
        if role.entry {
            abi::PROGRAM_ENTRY.to_owned()
        } else {
            mangled(BODY)
        }
    }

    /// The symbols of the lowered `text` that belong to the units of the
    /// program, as `(kind, linkage, name)`, in the order of the text: every
    /// definition, which is `define` with the linkage `internal` or
    /// `external`, and every declaration of a function of a unit (AZ-0303),
    /// which is `declare`, external. The services of the runtime and the
    /// intrinsics, which are declarations too, are left out.
    fn symbols(text: &str) -> Vec<(&'static str, &'static str, String)> {
        text.lines()
            .filter(|line| line.starts_with("define ") || line.starts_with("declare "))
            .filter(|line| !line.starts_with("declare ") || name_of(line).starts_with("azro_fn_"))
            .map(|line| {
                let kind = if line.starts_with("define ") {
                    "define"
                } else {
                    "declare"
                };
                let linkage = if line.starts_with("define internal ") {
                    "internal"
                } else {
                    "external"
                };
                (kind, linkage, name_of(line))
            })
            .collect()
    }

    /// The names of the definitions with external linkage in the lowered
    /// `text`: what the object of the unit exposes.
    fn exposed(text: &str) -> Vec<String> {
        symbols(text)
            .into_iter()
            .filter(|(kind, linkage, _)| *kind == "define" && *linkage == "external")
            .map(|(_, _, name)| name)
            .collect()
    }

    /// The linkage of the definition `name` in the lowered `text`: `internal`
    /// or `external`.
    fn linkage(text: &str, name: &str) -> &'static str {
        symbols(text)
            .into_iter()
            .find(|(kind, _, symbol)| *kind == "define" && symbol == name)
            .map(|(_, linkage, _)| linkage)
            .unwrap_or_else(|| panic!("no definition of {name}:\n{text}"))
    }

    /// The name a `define` or `declare` line gives its function, without `@`.
    fn name_of(line: &str) -> String {
        let start = line.find('@').expect("a line that names a function");
        line[start + 1..]
            .split(['(', ' '])
            .next()
            .unwrap_or_default()
            .to_owned()
    }

    /// The declaration in a unit of the function whose symbol is `name`
    /// (AZ-0303): the name is the symbol of its definition in another unit,
    /// and there is no block.
    fn declaration(name: &str) -> Function {
        let mut declaration = g();
        declaration.name = FnName::from(name.to_owned());
        declaration.blocks.clear();
        declaration
    }

    #[test]
    fn a_module_lowered_without_a_role_lowers_as_the_entry_unit() {
        let _guard = lock();
        let ir = unit();
        let context = Context::create();
        let without = lower_module(&context, &ir).unwrap_or_else(|error| panic!("{error}"));
        let without = without.print_to_string().to_string();
        assert_eq!(
            without,
            lowered(&ir, &UnitRole::entry()),
            "a module lowered without a role and the entry unit lower to the same text"
        );
        assert_eq!(
            symbols(&without),
            vec![
                ("define", "internal", mangled("f")),
                ("define", "internal", mangled("g")),
                ("define", "external", body_of(&UnitRole::entry())),
                ("define", "internal", entry_of("f")),
                ("define", "internal", entry_of("g")),
            ],
            "{without}"
        );
    }

    /// R-V5, the entry unit: it defines `azro_program_main`, and nothing
    /// else of it has external linkage.
    #[test]
    fn the_entry_unit_exports_its_program_entry_alone() {
        let _guard = lock();
        let text = lowered(&unit(), &UnitRole::entry());
        assert_eq!(
            exposed(&text),
            vec![abi::PROGRAM_ENTRY.to_owned()],
            "the entry unit defines one external symbol:\n{text}"
        );
        assert!(
            !text.contains(&mangled(BODY)),
            "the body of the entry unit is not a symbol of a unit:\n{text}"
        );
    }

    /// R-V5, the other units: the module body of a unit that is not the
    /// entry is the symbol the initialization calls.
    #[test]
    fn the_body_of_a_unit_that_is_not_the_entry_is_exported_under_its_mangled_name() {
        let _guard = lock();
        let text = lowered(&unit(), &imported(&["f"]));
        assert!(
            text.contains(&format!("define void @{}(ptr", mangled(BODY))),
            "the body is defined under the mangling of `{BODY}` in its unit:\n{text}"
        );
        assert_eq!(linkage(&text, &mangled(BODY)), "external", "{text}");
        assert!(
            symbols(&text)
                .iter()
                .all(|(_, _, name)| name.as_str() != abi::PROGRAM_ENTRY),
            "the entry of the program is defined by the entry unit alone:\n{text}"
        );
    }

    /// R-V2: a definition the unit exports, and its dynamic entry, are the
    /// symbols another unit may call.
    #[test]
    fn an_exported_definition_and_its_dynamic_entry_have_external_linkage() {
        let _guard = lock();
        let text = lowered(&unit(), &imported(&["f"]));
        assert_eq!(
            linkage(&text, &mangled("f")),
            "external",
            "the exported definition, under its mangled name:\n{text}"
        );
        assert_eq!(
            linkage(&text, &entry_of("f")),
            "external",
            "the dynamic entry of the exported definition:\n{text}"
        );
    }

    /// R-V1: a definition the unit does not export has internal linkage in
    /// the object of its unit: no other unit can name it, and the linker
    /// cannot see it. Its dynamic entry too.
    #[test]
    fn a_definition_the_unit_does_not_export_stays_internal_with_its_dynamic_entry() {
        let _guard = lock();
        let text = lowered(&unit(), &imported(&["f"]));
        assert_eq!(
            linkage(&text, &mangled("g")),
            "internal",
            "the definition the unit does not export:\n{text}"
        );
        assert_eq!(
            linkage(&text, &entry_of("g")),
            "internal",
            "the dynamic entry of that definition:\n{text}"
        );
    }

    /// The principal outcome: the whole symbol table of the object of a
    /// unit that is not the entry, which exports `f` alone.
    #[test]
    fn the_object_of_a_unit_that_is_not_the_entry_exposes_its_body_and_its_exports_alone() {
        let _guard = lock();
        let text = lowered(&unit(), &imported(&["f"]));
        assert_eq!(
            symbols(&text),
            vec![
                ("define", "external", mangled("f")),
                ("define", "internal", mangled("g")),
                ("define", "external", mangled(BODY)),
                ("define", "external", entry_of("f")),
                ("define", "internal", entry_of("g")),
            ],
            "{text}"
        );
        assert_eq!(
            exposed(&text),
            vec![mangled("f"), mangled(BODY), entry_of("f")],
            "{text}"
        );
    }

    /// A declaration (AZ-0303) names a definition of another unit: it stays
    /// an external declaration whatever the role of its unit, and it is no
    /// definition, so an export of its name exposes nothing more.
    #[test]
    fn a_declaration_stays_an_external_declaration_whatever_the_role() {
        let _guard = lock();
        let name = abi::mangle_function("c", "h");
        let ir = unit_of(vec![declaration(&name), body(&[])]);
        for role in [UnitRole::entry(), imported(&[]), imported(&[name.as_str()])] {
            let text = lowered(&ir, &role);
            assert_eq!(
                symbols(&text),
                vec![
                    ("declare", "external", name.clone()),
                    ("define", "external", body_of(&role)),
                ],
                "the role {role:?}:\n{text}"
            );
        }
    }

    /// A unit reduced to its module body: a unit that is not the entry
    /// exposes that body alone.
    #[test]
    fn a_unit_reduced_to_its_body_exposes_it() {
        let _guard = lock();
        let text = lowered(&unit_of(vec![body(&[])]), &imported(&[]));
        assert_eq!(
            symbols(&text),
            vec![("define", "external", mangled(BODY))],
            "{text}"
        );
    }

    /// The dynamic entry of an exported definition has external linkage when
    /// the lowering generates one: a definition no function value names has
    /// none, and the export exposes the definition alone.
    #[test]
    fn an_exported_definition_without_a_dynamic_entry_exposes_one_symbol() {
        let _guard = lock();
        let text = lowered(&unit_of(vec![f(), body(&[])]), &imported(&["f"]));
        assert_eq!(
            symbols(&text),
            vec![
                ("define", "external", mangled("f")),
                ("define", "external", mangled(BODY)),
            ],
            "{text}"
        );
    }

    /// The exports name definitions of the unit, which alone have a linkage
    /// to change: a name that is not one changes nothing.
    #[test]
    fn an_exported_name_no_definition_of_the_unit_carries_changes_nothing() {
        let _guard = lock();
        let ir = unit();
        assert_eq!(
            lowered(&ir, &imported(&[])),
            lowered(&ir, &imported(&[BODY, "nowhere"])),
            "the body is external by the role of its unit, and a name without a definition \
             names nothing"
        );
    }
}
