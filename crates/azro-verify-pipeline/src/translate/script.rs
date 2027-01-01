//! The ownership facts of a function: the events the translation records in
//! the order of its walk ([`Event`]), the script that holds them ([`Script`])
//! and the replay that turns them into the `Body` `azro-analysis` decides
//! ([`ownership_body`]). Every method of the translation that binds, reads,
//! writes, calls or branches on a name of a `mem explicit` function records
//! it here. It hands `Script` and `ownership_body` to the translation; it
//! reads no field of `Builder`.

use std::cell::RefCell;
use std::collections::HashMap;

use azro_ownership::{Argument, Body, BodyBuilder, LocalId, LocalKind, Operand, Place, Position};

/// An ownership fact of the fragment, before its position in the body is
/// known to the builder.
#[derive(Debug)]
pub(super) enum Event {
    Parameter {
        name: String,
        at: Position,
    },
    Local {
        name: String,
        at: Position,
    },
    Write {
        name: String,
        at: Position,
    },
    Copy {
        target: String,
        source: String,
        at: Position,
    },
    Read {
        name: String,
        at: Position,
    },
    Branch {
        condition: String,
        then: Vec<Event>,
        otherwise: Vec<Event>,
        merged: Vec<String>,
        at: Position,
    },
    Return {
        value: Option<String>,
        at: Position,
    },
    /// A call of a function of the file, which may fail: the analysis
    /// derives from it the edge of the error block and the ladder that
    /// releases there every owner held across the call (AZ-0145). The
    /// arguments are the names of the locals the call reads; an argument
    /// of another form has its reads recorded before the call.
    Call {
        callee: String,
        arguments: Vec<String>,
        at: Position,
    },
    // The forms of the explicit domain (AZ-0145, section 1.4, item 3),
    // replayed through the builder of `azro-ownership`.
    /// `own o`: an owner declared, not initialized.
    Owner {
        name: String,
        at: Position,
    },
    /// `own o = alloc T(v)` or `o = alloc T(v)`: the owner receives a block
    /// through R20, which may fail: the analysis derives from the statement
    /// an error edge to the block of error handling, where the ladder
    /// releases every owner held across the allocation (AZ-0145, the error
    /// edges of an allocation). On that edge the owner itself holds no
    /// value: its old one is released before the service is called.
    Init {
        name: String,
        at: Position,
    },
    /// A call of the print service (R3) inside a `mem explicit` function,
    /// which may fail: like a call that may fail, it gives the analysis an
    /// error edge to the block of error handling and the ladder that
    /// releases there every owner held across the print (AZ-0145, the error
    /// edges of a print). The service reads no local of the ownership body.
    Print {
        at: Position,
    },
    /// A division or a modulo inside a `mem explicit` function, which may
    /// fail on a divisor of zero: the integer true division, the integer floor
    /// division and modulo (R5 and R6) and the float division, floor division
    /// and modulo test their divisor and raise. Like a call that may fail, it
    /// gives the analysis an error edge to the block of error handling and the
    /// ladder that releases there every owner held across it (AZ-0145, rule
    /// 8; V2 of the review VERIFY-57). The operands were read before, so the
    /// service reads no local of the ownership body.
    Division {
        at: Position,
    },
    /// `let r = &o` or `let s = r`: a reference local declared.
    RefLocal {
        name: String,
        at: Position,
    },
    /// `r = &o`: the shared borrow of the owner.
    Borrow {
        result: String,
        place: String,
        at: Position,
    },
    /// `release(o)`.
    Release {
        name: String,
        at: Position,
    },
}

/// The ownership facts of a function, in the order of the walk of its body.
#[derive(Debug, Default)]
pub(super) struct Script {
    events: Vec<Event>,
}

impl Script {
    pub(super) fn mark(&self) -> usize {
        self.events.len()
    }

    pub(super) fn cut(&mut self, mark: usize) -> Vec<Event> {
        self.events.split_off(mark)
    }

    pub(super) fn parameter(&mut self, name: &str, at: Position) {
        self.events.push(Event::Parameter {
            name: name.to_owned(),
            at,
        });
    }

    pub(super) fn local(&mut self, name: &str, at: Position) {
        self.events.push(Event::Local {
            name: name.to_owned(),
            at,
        });
    }

    pub(super) fn write(&mut self, name: &str, at: Position) {
        self.events.push(Event::Write {
            name: name.to_owned(),
            at,
        });
    }

    pub(super) fn copy(&mut self, target: &str, source: &str, at: Position) {
        self.events.push(Event::Copy {
            target: target.to_owned(),
            source: source.to_owned(),
            at,
        });
    }

    pub(super) fn read(&mut self, name: &str, at: Position) {
        self.events.push(Event::Read {
            name: name.to_owned(),
            at,
        });
    }

    pub(super) fn return_(&mut self, value: Option<&str>, at: Position) {
        self.events.push(Event::Return {
            value: value.map(str::to_owned),
            at,
        });
    }

    pub(super) fn call(&mut self, callee: &str, arguments: Vec<String>, at: Position) {
        self.events.push(Event::Call {
            callee: callee.to_owned(),
            arguments,
            at,
        });
    }

    pub(super) fn owner(&mut self, name: &str, at: Position) {
        self.events.push(Event::Owner {
            name: name.to_owned(),
            at,
        });
    }

    pub(super) fn init(&mut self, name: &str, at: Position) {
        self.events.push(Event::Init {
            name: name.to_owned(),
            at,
        });
    }

    pub(super) fn print(&mut self, at: Position) {
        self.events.push(Event::Print { at });
    }

    pub(super) fn divide(&mut self, at: Position) {
        self.events.push(Event::Division { at });
    }

    pub(super) fn ref_local(&mut self, name: &str, at: Position) {
        self.events.push(Event::RefLocal {
            name: name.to_owned(),
            at,
        });
    }

    pub(super) fn borrow(&mut self, result: &str, place: &str, at: Position) {
        self.events.push(Event::Borrow {
            result: result.to_owned(),
            place: place.to_owned(),
            at,
        });
    }

    pub(super) fn release(&mut self, name: &str, at: Position) {
        self.events.push(Event::Release {
            name: name.to_owned(),
            at,
        });
    }

    pub(super) fn branch(
        &mut self,
        condition: &str,
        then: Vec<Event>,
        otherwise: Vec<Event>,
        merged: Vec<String>,
        at: Position,
    ) {
        self.events.push(Event::Branch {
            condition: condition.to_owned(),
            then,
            otherwise,
            merged,
            at,
        });
    }
}

fn place(local: LocalId) -> Place {
    BodyBuilder::place(local)
}

fn local_id(locals: &RefCell<HashMap<String, LocalId>>, name: &str) -> LocalId {
    *locals
        .borrow()
        .get(name)
        .expect("a local the translation defined")
}

/// Builds the ownership facts of the integer fragment: every local is a
/// `Copy` local of the automatic memory.
fn replay(builder: &mut BodyBuilder, locals: &RefCell<HashMap<String, LocalId>>, events: &[Event]) {
    for event in events {
        match event {
            Event::Parameter { name, at } => {
                let id = builder.parameter(name, LocalKind::Copy, *at);
                locals.borrow_mut().insert(name.clone(), id);
            }
            Event::Local { name, at } => {
                let id = builder.local(name, LocalKind::Copy, *at);
                builder.init(place(id), *at);
                locals.borrow_mut().insert(name.clone(), id);
            }
            Event::Write { name, at } => {
                let id = local_id(locals, name);
                builder.write(place(id), *at);
            }
            Event::Copy { target, source, at } => {
                let target = local_id(locals, target);
                let source = local_id(locals, source);
                builder.copy(place(target), place(source), *at);
            }
            Event::Read { name, at } => {
                let id = local_id(locals, name);
                builder.read(place(id), *at);
            }
            Event::Return { value, at } => {
                let operand = value.as_ref().map_or(Operand::None, |name| {
                    Operand::Place(place(local_id(locals, name)))
                });
                builder.return_(operand, *at);
            }
            // A call of a function of the file may fail: its statement
            // carries the error edge of the CFG to the block of error
            // handling, where the ladder releases the owners held across
            // it. Each argument named is read by the call (`Argument::Read`:
            // an owner or a reference is no argument, rule 4).
            Event::Call {
                callee,
                arguments,
                at,
            } => {
                let arguments = arguments
                    .iter()
                    .map(|name| Argument::Read(place(local_id(locals, name))))
                    .collect();
                builder.call(callee, arguments, true, *at);
            }
            // The explicit domain: an owner is a local of pure memory, its
            // initialization an `Init`, a reference a shared reference local.
            // A read of the owner itself (`*o`) is a `Read` of the local, as
            // a use through a reference is a `Read` of the reference.
            Event::Owner { name, at } => {
                let id = builder.local(name, LocalKind::Owner, *at);
                locals.borrow_mut().insert(name.clone(), id);
            }
            // The allocation through R20 may fail: its statement carries
            // the error edge of the CFG to the block of error handling.
            Event::Init { name, at } => {
                let id = local_id(locals, name);
                builder.raising_init(place(id), *at);
            }
            // The print service may fail (R3): the same error edge as a call
            // that may fail, and no argument.
            Event::Print { at } => {
                builder.call("print", Vec::new(), true, *at);
            }
            // A division or a modulo may fail on a divisor of zero: the same
            // error edge as a call that may fail, and no argument.
            Event::Division { at } => {
                builder.call("division", Vec::new(), true, *at);
            }
            Event::RefLocal { name, at } => {
                let id = builder.local(name, LocalKind::SharedRef, *at);
                locals.borrow_mut().insert(name.clone(), id);
            }
            Event::Borrow {
                result,
                place: owner,
                at,
            } => {
                let result = local_id(locals, result);
                let owner = local_id(locals, owner);
                builder.shared_borrow(result, place(owner), *at);
            }
            Event::Release { name, at } => {
                let id = local_id(locals, name);
                builder.release(place(id), *at);
            }
            Event::Branch {
                condition,
                then,
                otherwise,
                merged,
                at,
            } => {
                let condition = local_id(locals, condition);
                let saved = locals.borrow().clone();
                // The else arm replays with the names the `if` started with
                // (AZ-0140; F1 of VERIFY-55): a merge nested in it (an
                // `elif`) otherwise found the local the then arm declared,
                // wrote into it instead of declaring its own, and the move
                // checker refused the program. The names the arms declare
                // alone are declared again by the merge below. Each arm
                // restores them (F4 of VERIFY-58): the replay no longer
                // depends on the order the builder runs the two arms in.
                builder.if_else(
                    condition,
                    *at,
                    |builder| {
                        *locals.borrow_mut() = saved.clone();
                        replay(builder, locals, then)
                    },
                    |builder| {
                        *locals.borrow_mut() = saved.clone();
                        replay(builder, locals, otherwise)
                    },
                );
                *locals.borrow_mut() = saved;
                for name in merged {
                    // The lookup ends before the declaration of a name the
                    // arms defined alone: a second borrow of the map under
                    // the first one panics.
                    let existing = locals.borrow().get(name).copied();
                    match existing {
                        Some(id) => builder.write(place(id), *at),
                        None => {
                            let id = builder.local(name, LocalKind::Copy, *at);
                            builder.init(place(id), *at);
                            locals.borrow_mut().insert(name.clone(), id);
                        }
                    }
                }
            }
        }
    }
}

pub(super) fn ownership_body(name: &str, script: &Script, end: Position) -> Body {
    let mut builder = BodyBuilder::new(name, "verified file");
    let locals = RefCell::new(HashMap::new());
    replay(&mut builder, &locals, &script.events);
    builder.finish(end)
}
