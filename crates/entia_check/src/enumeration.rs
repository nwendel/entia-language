//! Enumerations (SPEC.md §7.53): `enumeration AuditOption refines
//! DefinitionKey { never := "never" ... }`. The syntax already made it the
//! refinement it means, with the rule `isCase`, and one constant per case;
//! this module checks what §7.53.1 asks of the declaration itself.

use crate::Checker;
use crate::core::Ty;
use entia_diagnostics::{Code, Diagnostic};
use entia_syntax::ast::{Decl, DeclKind, UnaryOp, ValueExpr, ValueExprKind, enumeration_literal};

/// The value of a case's literal, to compare cases: the text of a
/// `String`, the digits of an `Int` with `-` in front when negative.
pub(crate) fn literal_key(value: &ValueExpr) -> Option<String> {
    match &value.ungrouped().kind {
        ValueExprKind::String(text) => Some(format!("\"{text}")),
        ValueExprKind::Integer(digits) => Some(digits.trim_start_matches('0').to_string()),
        ValueExprKind::Unary {
            op: UnaryOp::Neg,
            of,
            ..
        } => match &of.kind {
            ValueExprKind::Integer(digits) => {
                let digits = digits.trim_start_matches('0');
                Some(if digits.is_empty() {
                    String::new()
                } else {
                    format!("-{digits}")
                })
            }
            _ => None,
        },
        _ => None,
    }
}

impl<'a> Checker<'a> {
    /// The base, its cases and their values (SPEC.md §7.53.1).
    pub(crate) fn enumeration(&mut self, path: &str, decl: &Decl) {
        let (Some(name), Some(enumeration), Some(base)) =
            (&decl.name, &decl.enumeration, &decl.refines)
        else {
            return;
        };
        // A base whose values are not `Int` or `String` is reserved; one
        // that is no value is `E0260`, reported with the refinement.
        let kind = self.declared.get(base.name.text.as_str()).map(|d| d.kind);
        let invalid_base = matches!(base.name.text.as_str(), "List" | "Option")
            || matches!(
                kind,
                Some(DeclKind::Shape | DeclKind::Entity | DeclKind::Aggregate)
            );
        if !invalid_base
            && let Some(ty) = self.resolve(base)
            && !matches!(ty.erased(), Ty::Int | Ty::String)
        {
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    path,
                    base.name.span,
                    format!(
                        "an enumeration of `{}` is not supported yet; an enumeration refines \
                         `Int`, `String`, or a refinement of one of them",
                        base.name.text
                    ),
                )
                .with_found(format!("enumeration of {}", base.name.text)),
            );
            return;
        }
        if invalid_base {
            return;
        }
        if enumeration.cases.is_empty() {
            if !decl.has_broken_members {
                self.report(
                    Diagnostic::new(
                        Code::InvalidEnumeration,
                        path,
                        name.span,
                        format!(
                            "the enumeration `{}` has no cases; write one per line, as in \
                             `never := \"never\"`",
                            name.text
                        ),
                    )
                    .with_found(name.text.clone()),
                );
            }
            return;
        }
        let mut seen: Vec<(String, &entia_syntax::ast::Name)> = Vec::new();
        for case in &enumeration.cases {
            if !enumeration_literal(&case.value) {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        path,
                        case.value.span,
                        format!(
                            "the value of the case `{}` must be a literal for now, a text or a \
                             number",
                            case.name.text
                        ),
                    )
                    .with_found("enumeration case that is not a literal"),
                );
                continue;
            }
            let Some(key) = literal_key(&case.value) else {
                continue;
            };
            if let Some((_, first)) = seen.iter().find(|(k, _)| *k == key) {
                self.report(
                    Diagnostic::new(
                        Code::InvalidEnumeration,
                        path,
                        case.value.span,
                        format!(
                            "the cases `{}` and `{}` of `{}` have the same value; each case \
                             needs a value of its own",
                            first.text, case.name.text, name.text
                        ),
                    )
                    .with_found(case.name.text.clone())
                    .with_related(
                        path,
                        first.span,
                        "first case with this value",
                    ),
                );
            } else {
                seen.push((key, &case.name));
            }
        }
    }

    /// The cases of the enumeration `name`, in the order written; `None`
    /// when `name` is no enumeration (SPEC.md §7.53).
    pub(crate) fn enumeration_cases(
        &self,
        name: &str,
    ) -> Option<&'a [entia_syntax::ast::EnumerationCase]> {
        let declared = self.declared.get(name)?;
        Some(&declared.decl.enumeration.as_ref()?.cases)
    }
}
