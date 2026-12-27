//! Enumerations (SPEC.md §7.53): `enumeration AuditOption refines
//! DefinitionKey { never := "never" ... }`. The syntax already made it the
//! refinement it means, with the rule `isCase`, and one constant per case;
//! this module checks what §7.53.1 asks of the declaration itself.

use crate::Checker;
use crate::core::Ty;
use crate::dates::{is_date, is_instant, one_way};
use crate::run::{Expr, is_one_word};
use entia_diagnostics::{Code, Diagnostic};
use entia_syntax::ast::{Decl, DeclKind, UnaryOp, ValueExpr, ValueExprKind, enumeration_literal};

/// The value of a case, whose literal is `value`, of an enumeration of `base`
/// (SPEC.md §7.53.1); `None` for a literal that is not of that type, which is
/// reported where the case is checked as a constant.
pub(crate) fn case_value(base: &Ty, value: &ValueExpr) -> Option<Expr> {
    let (minus, literal) = match &value.ungrouped().kind {
        ValueExprKind::Unary {
            op: UnaryOp::Neg,
            of,
            ..
        } => ("-", &of.kind),
        kind => ("", kind),
    };
    Some(match (literal, base.erased()) {
        (ValueExprKind::Integer(digits), Ty::Int) => {
            Expr::Int(format!("{minus}{digits}").parse().ok()?)
        }
        (ValueExprKind::Integer(digits) | ValueExprKind::Decimal(digits), Ty::Decimal) => {
            let zero = digits.bytes().all(|c| matches!(c, b'0' | b'.'));
            let minus = if zero { "" } else { minus };
            Expr::Dec(format!("{minus}{digits}"))
        }
        (ValueExprKind::String(text), Ty::String) => Expr::Text(text.clone()),
        (ValueExprKind::String(text), Ty::Date) if is_date(text) => Expr::Text(text.clone()),
        (ValueExprKind::String(text), Ty::Instant) if is_instant(text) => Expr::Text(one_way(text)),
        (ValueExprKind::Bool(is), Ty::Bool) => Expr::Bool(*is),
        _ => return None,
    })
}

/// Whether two cases have equal values: a `Decimal` by its number (SPEC.md
/// §12.3.1).
fn same_value(a: &Expr, b: &Expr) -> bool {
    let number = |digits: &str| match digits.contains('.') {
        true => (digits.trim_end_matches('0').trim_end_matches('.')).to_string(),
        false => digits.to_string(),
    };
    match (a, b) {
        (Expr::Dec(a), Expr::Dec(b)) => number(a) == number(b),
        _ => a == b,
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
        // A base whose values are not one plain word is reserved; one
        // that is no value is `E0260`, reported with the refinement.
        let kind = self.declared.get(base.name.text.as_str()).map(|d| d.kind);
        let invalid_base = matches!(base.name.text.as_str(), "List" | "Option")
            || matches!(
                kind,
                Some(DeclKind::Shape | DeclKind::Entity | DeclKind::Aggregate)
            );
        let ty = match invalid_base {
            true => return,
            false => self.resolve(base),
        };
        if let Some(ty) = &ty
            && !is_one_word(&ty.erased())
        {
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    path,
                    base.name.span,
                    format!(
                        "an enumeration of `{}` is not supported yet; an enumeration refines \
                         an `Int`, a `Decimal`, a `String`, a `Bool`, a `Date`, an `Instant`, or a \
                         refinement of one of them",
                        base.name.text
                    ),
                )
                .with_found(format!("enumeration of {}", base.name.text)),
            );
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
        let mut seen: Vec<(Expr, &entia_syntax::ast::Name)> = Vec::new();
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
            let Some(key) = ty.as_ref().and_then(|ty| case_value(ty, &case.value)) else {
                continue;
            };
            if let Some((_, first)) = seen.iter().find(|(k, _)| same_value(k, &key)) {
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
