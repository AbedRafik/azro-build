//! The graph of the resolved imports: the dependency cycles (R-C1) and the
//! order of the units (R-D5), both read from one depth-first walk from the
//! entry that follows the import statements of every unit in source order.

use super::walk::WalkedUnit;
use super::{Diagnostic, E_IMPORT_CYCLE, Import, Unit, shown};

/// The diagnostics of the dependency cycles: one per cycle the depth-first
/// walk meets, at the import that closes it, with one note per edge
/// (`a.az:3:1: imports util`) and the cycle in order last (`the cycle is a
/// -> util -> a`).
pub(super) fn cycles(units: &[WalkedUnit]) -> Vec<Diagnostic> {
    let (_, cycles) = depth_first(units);
    cycles
        .iter()
        .map(|edges| cycle_diagnostic(units, edges))
        .collect()
}

/// The units in the order of the design (R-D5): by the depth of the longest
/// chain of imports from the entry, the deepest first, then by the bytes of
/// their module names. Every unit comes after the units it imports, and the
/// entry, at depth 0, is last. The order is read from the graph alone.
pub(super) fn ordered(units: Vec<WalkedUnit>) -> Vec<Unit> {
    let (post_order, _) = depth_first(&units);
    let mut depth = vec![0usize; units.len()];
    // The reverse post-order visits a unit after every unit that imports
    // it, so the depth of a unit is final when its imports are relaxed.
    for &unit in post_order.iter().rev() {
        for import in &units[unit].imports {
            depth[import.unit] = depth[import.unit].max(depth[unit] + 1);
        }
    }
    let mut by_rule: Vec<usize> = (0..units.len()).collect();
    by_rule.sort_by(|&first, &second| {
        depth[second]
            .cmp(&depth[first])
            .then_with(|| units[first].module_name.cmp(&units[second].module_name))
    });
    // The old index of each unit becomes its new one in the imports.
    let mut position = vec![0usize; units.len()];
    for (new, old) in by_rule.into_iter().enumerate() {
        position[old] = new;
    }
    let mut units = units;
    for unit in &mut units {
        for import in &mut unit.imports {
            import.unit = position[import.unit];
        }
    }
    let mut sorted: Vec<(usize, WalkedUnit)> = depth.into_iter().zip(units).collect();
    sorted.sort_by(|first, second| {
        second
            .0
            .cmp(&first.0)
            .then_with(|| first.1.module_name.cmp(&second.1.module_name))
    });
    sorted
        .into_iter()
        .map(|(_, unit)| Unit {
            path: unit.path,
            module_name: unit.module_name,
            imports: unit.imports,
        })
        .collect()
}

/// The depth-first walk of the resolved imports from the entry.
///
/// It gives the post-order of the units (a unit after every unit it
/// imports) and the cycles. A cycle is the stack of the units being
/// visited, from the unit met again to the one whose import met it; it is
/// returned as its edges, `(unit, index of the import in that unit)`, the
/// edge that closes it last. A cycle has at least that edge.
fn depth_first(units: &[WalkedUnit]) -> (Vec<usize>, Vec<Vec<(usize, usize)>>) {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Mark {
        Unvisited,
        Active,
        Done,
    }

    let mut marks = vec![Mark::Unvisited; units.len()];
    marks[0] = Mark::Active;
    // Each frame is a unit on the stack and the number of its imports
    // already read.
    let mut stack = vec![(0usize, 0usize)];
    let mut post_order = Vec::with_capacity(units.len());
    let mut cycles = Vec::new();
    while let Some(frame) = stack.last_mut() {
        let unit = frame.0;
        let Some(import) = units[unit].imports.get(frame.1) else {
            stack.pop();
            marks[unit] = Mark::Done;
            post_order.push(unit);
            continue;
        };
        frame.1 += 1;
        match marks[import.unit] {
            Mark::Unvisited => {
                marks[import.unit] = Mark::Active;
                stack.push((import.unit, 0));
            }
            Mark::Active => {
                let start = stack
                    .iter()
                    .position(|&(seen, _)| seen == import.unit)
                    .expect("a unit being visited is on the stack");
                let edges: Vec<(usize, usize)> = stack[start..]
                    .iter()
                    .map(|&(seen, read)| (seen, read - 1))
                    .collect();
                cycles.push(edges);
            }
            Mark::Done => {}
        }
    }
    (post_order, cycles)
}

/// One cycle as a diagnostic: at the import that closes it.
fn cycle_diagnostic(units: &[WalkedUnit], edges: &[(usize, usize)]) -> Diagnostic {
    let &(closing, last) = edges
        .last()
        .expect("a cycle has at least its closing import");
    let import = &units[closing].imports[last];
    let mut names: Vec<&str> = edges
        .iter()
        .map(|&(unit, _)| units[unit].module_name.as_str())
        .collect();
    names.push(names[0]);
    let mut notes: Vec<String> = edges
        .iter()
        .map(|&(unit, index)| {
            let import = &units[unit].imports[index];
            format!(
                "{}:{}:{}: imports {}",
                shown(&units[unit].path),
                import.line,
                import.column,
                dotted(import)
            )
        })
        .collect();
    notes.push(format!("the cycle is {}", names.join(" -> ")));
    Diagnostic {
        code: E_IMPORT_CYCLE,
        file: units[closing].path.clone(),
        line: import.line,
        column: import.column,
        message: format!("`{}` closes a dependency cycle", dotted(import)),
        notes,
    }
}

/// The dotted path of an import as written.
fn dotted(import: &Import) -> String {
    import.segments.join(".")
}
