//! The body of a `try` and a lambda are lifted into a function of the module
//! named by the position of the construct ([`super::Builder::try_statement`],
//! [`super::Builder::lambda`]). A `try` or a lambda written in a `finally` is
//! translated on both paths of the `try` of the `finally`, since the `finally`
//! is: its body is lifted once, by the first path that meets it, and the other
//! path calls the function the first path lifted, through the guarded call of
//! the `try` or the closure the lambda builds there (AZ-0175 and AZ-0182, the
//! decisions (524) and (531)); lifted on both, the module would declare one
//! function under one name twice, which the verifier refuses (V4). The lifted
//! body reads a parameter or a local of the enclosing function through the
//! environment each call builds, so the paths must give it the same names of
//! the same types; a construct in a `finally` whose body they do not give
//! alike is refused by name at the position of the construct, in the form of
//! the signals of a `finally` ([`super::leaving`]).
//!
//! [`Builder::lift_once`] keeps the names and the types each lift captured,
//! [`unalike`] names the first the two paths do not give alike, and
//! [`Construct::refusal`] spells the refusal.

use std::collections::{BTreeMap, BTreeSet};

use azro_ir::Type;

use super::{Builder, describe_type};

/// The construct whose body is lifted into a function of the module named by
/// its position: the refusal names it.
#[derive(Clone, Copy)]
pub(super) enum Construct {
    /// The body of a `try`.
    Try,
    /// A lambda.
    Lambda,
}

impl Construct {
    /// The refusal by name of the construct in a `finally`: the local its
    /// body reads (`name`), the type the two paths give it (`None`: no local
    /// of the enclosing function of that name on that path), what the two
    /// paths must give the lifted body, and the limit it meets.
    fn refusal(self, unalike: (&str, Option<&Type>, Option<&Type>)) -> String {
        let (name, lifted, now) = unalike;
        let (construct, lift) = match self {
            Construct::Try => (
                "a `try`",
                "the body of the nested `try` is lifted into one function that the two paths call",
            ),
            Construct::Lambda => (
                "a lambda",
                "the lambda is lifted into one function, and each path builds its own closure of \
                 it",
            ),
        };
        let bound = |ty: Option<&Type>| {
            ty.map_or(
                "no local of the enclosing function".to_owned(),
                describe_type,
            )
        };
        format!(
            "{construct} inside the body of a `finally`, whose body reads `{name}`: the `finally` runs \
             on the two paths of its `try`, and {lift}, so the two paths must give it the same names \
             of the same types; `{name}` is {} on one path of the `try` and {} on the other; \
             {construct} in a `finally` that reads a local the two paths do not give alike is \
             outside this slice",
            bound(lifted),
            bound(now)
        )
    }
}

impl<'a> Builder<'a> {
    /// Whether the body of `construct` named `name` is to be lifted now:
    /// `Ok(true)` when no body of that name was lifted in this function yet;
    /// `Ok(false)` when one was and the path being translated gives it, with
    /// `captures`, the same names of the same types as the lift, so the
    /// function the first path lifted is called again, or closed over again,
    /// and not lifted again; `Err` holds the refusal by name when the two
    /// paths disagree.
    pub(super) fn lift_once(
        &mut self,
        construct: Construct,
        name: &str,
        captures: &[(String, Type)],
    ) -> Result<bool, String> {
        let lifted = self
            .lifted
            .iter()
            .find(|(lifted, _)| lifted == name)
            .map(|(_, lifted)| lifted);
        let Some(lifted) = lifted else {
            self.lifted.push((name.to_owned(), captures.to_vec()));
            return Ok(true);
        };
        match unalike(lifted, captures) {
            None => Ok(false),
            Some(unalike) => Err(construct.refusal(unalike)),
        }
    }
}

/// The captures of a path, by name.
fn by_name(captures: &[(String, Type)]) -> BTreeMap<&str, &Type> {
    captures
        .iter()
        .map(|(name, ty)| (name.as_str(), ty))
        .collect()
}

/// The first name the lift (`lifted`) and the path being translated (`now`)
/// do not give the lifted body alike, with its type on each path (`None`: no
/// local of the enclosing function of that name on that path): `None` when
/// the two paths give it the same names of the same types.
fn unalike<'t>(
    lifted: &'t [(String, Type)],
    now: &'t [(String, Type)],
) -> Option<(&'t str, Option<&'t Type>, Option<&'t Type>)> {
    let (lifted, now) = (by_name(lifted), by_name(now));
    let names: BTreeSet<&str> = lifted.keys().chain(now.keys()).copied().collect();
    names
        .into_iter()
        .find_map(|name| match (lifted.get(name), now.get(name)) {
            (Some(lifted), Some(now)) if lifted == now => None,
            (lifted, now) => Some((name, lifted.copied(), now.copied())),
        })
}

#[cfg(test)]
mod tests {
    use azro_ir::Type;

    use super::{Construct, unalike};

    fn capture(name: &str, ty: Type) -> (String, Type) {
        (name.to_owned(), ty)
    }

    #[test]
    fn two_paths_that_give_the_same_names_of_the_same_types_are_alike() {
        let lifted = vec![capture("k", Type::Int), capture("xs", Type::Dynamic)];
        let now = vec![capture("k", Type::Int), capture("xs", Type::Dynamic)];
        assert!(unalike(&lifted, &now).is_none());
        assert!(unalike(&[], &[]).is_none());
    }

    #[test]
    fn a_name_of_another_type_or_of_one_path_alone_is_the_first_unalike() {
        let lifted = vec![capture("k", Type::Int), capture("n", Type::Float)];
        // The same names, one of another type.
        let other_type = vec![capture("k", Type::Int), capture("n", Type::Str)];
        assert_eq!(
            unalike(&lifted, &other_type).map(|(name, ..)| name),
            Some("n")
        );
        // A local of the lift that this path binds no more.
        let unbound = vec![capture("n", Type::Float)];
        assert_eq!(unalike(&lifted, &unbound).map(|(name, ..)| name), Some("k"));
        // A local of this path that the lift did not capture.
        let rebound = vec![
            capture("k", Type::Int),
            capture("n", Type::Float),
            capture("z", Type::Bool),
        ];
        assert_eq!(unalike(&lifted, &rebound).map(|(name, ..)| name), Some("z"));
    }

    #[test]
    fn the_refusal_of_a_try_names_the_local_and_what_each_path_gives_it() {
        let types = Construct::Try.refusal(("x", Some(&Type::Int), Some(&Type::Str)));
        assert!(
            types.contains("`x` is an `int` on one path of the `try` and a `str` on the other"),
            "{types}"
        );
        let unbound = Construct::Try.refusal(("y", Some(&Type::Int), None));
        assert!(
            unbound.contains(
                "`y` is an `int` on one path of the `try` and no local of the enclosing function \
                 on the other"
            ),
            "{unbound}"
        );
        let fresh = Construct::Try.refusal(("z", None, Some(&Type::Bool)));
        assert!(
            fresh.contains(
                "`z` is no local of the enclosing function on one path of the `try` and a `bool` \
                 on the other"
            ),
            "{fresh}"
        );
        for text in [&types, &unbound, &fresh] {
            assert!(
                text.starts_with("a `try` inside the body of a `finally`, whose body reads"),
                "{text}"
            );
            assert!(
                text.contains(
                    "the body of the nested `try` is lifted into one function that the two \
                               paths call"
                ),
                "{text}"
            );
            assert!(
                text.ends_with(
                    "a `try` in a `finally` that reads a local the two paths do not give \
                                alike is outside this slice"
                ),
                "{text}"
            );
        }
    }

    #[test]
    fn the_refusal_of_a_lambda_has_the_form_of_a_finally_and_names_the_closure() {
        let text = Construct::Lambda.refusal(("x", Some(&Type::Int), Some(&Type::Dynamic)));
        assert!(
            text.starts_with("a lambda inside the body of a `finally`, whose body reads `x`: the \
                             `finally` runs on the two paths of its `try`, and the lambda is lifted \
                             into one function, and each path builds its own closure of it, so the \
                             two paths must give it the same names of the same types; `x` is an \
                             `int` on one path of the `try` and a boxed value on the other; a \
                             lambda in a `finally` that reads a local the two paths do not give alike \
                             is outside this slice"),
            "{text}"
        );
        assert!(!text.contains("`try` inside"), "{text}");
    }
}
