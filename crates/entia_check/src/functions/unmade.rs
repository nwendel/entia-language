//! What an expression is where its body is checked for every type (SPEC.md
//! §7.22.3): the functions it calls are made in each use, so it has no run
//! form there. What is known of a place (§7.61.3) is known of run forms, so it
//! gets one that stands for it, which nothing runs.

use super::known::is_place;
use super::{Checker, Cx, Expr, Scope, Typed, names_read};
use crate::generics::type_text;
use entia_diagnostics::Span;
use entia_syntax::ast::{Pattern, ValueExpr, ValueExprKind};

/// `e` without where it is written: two that are written alike are one. But a
/// `lambda` is a function of its own wherever one is.
fn as_written(e: &ValueExpr) -> String {
    use ValueExprKind as Kind;
    let named = |fields: &[(entia_syntax::ast::Name, ValueExpr)]| {
        let names: Vec<&str> = fields.iter().map(|(name, _)| name.text.as_str()).collect();
        names.join(" ")
    };
    let head = match &e.kind {
        Kind::Group(of) => return as_written(of),
        Kind::Integer(text) | Kind::Decimal(text) | Kind::Name(text) => text.clone(),
        Kind::String(text) => format!("{text:?}"),
        Kind::Template { texts, .. } => format!("{texts:?}"),
        Kind::Bool(is) => is.to_string(),
        Kind::None => "none".to_string(),
        Kind::Try { .. } => "try".to_string(),
        Kind::Call { name, .. } => format!("call {}", name.text),
        Kind::Record {
            name,
            args,
            fields,
            start,
        } => {
            let args: Vec<String> = args.iter().flatten().map(type_text).collect();
            let start = (start.iter()).map(|s| {
                format!(
                    "{}: {} {}",
                    s.dimension.text,
                    s.state.text,
                    named(&s.fields)
                )
            });
            let start: Vec<String> = start.collect();
            let args = args.join(", ");
            format!("new {}<{args}> {} {start:?}", name.text, named(fields))
        }
        Kind::With { fields, .. } => format!("with {}", named(fields)),
        Kind::Field { field, .. } => format!(".{}", field.text),
        Kind::Index { .. } => "index".to_string(),
        Kind::FieldCall { field, .. } => format!("call .{}", field.text),
        Kind::Apply { .. } => "apply".to_string(),
        Kind::List(_) => "list".to_string(),
        Kind::Unary { op, .. } => format!("{op:?}"),
        Kind::Binary { op, .. } => format!("{op:?}"),
        Kind::Lambda { params, .. } => {
            let params = params.iter().map(|(name, ty)| {
                let ty = ty.as_ref().map(type_text).unwrap_or_default();
                format!("{}: {ty}", name.text)
            });
            let params = params.collect::<Vec<_>>().join(", ");
            format!("lambda {params} at {:?}", e.span)
        }
        Kind::Is { cases, .. } => {
            let cases = cases.iter().map(|case| match case {
                Pattern::None(_) => "none".to_string(),
                Pattern::Named(ty) => type_text(ty),
                Pattern::Constant { owner, name } => format!("{}.{}", owner.text, name.text),
            });
            format!("is {}", cases.collect::<Vec<_>>().join(" or "))
        }
        Kind::Else { .. } => "else".to_string(),
        Kind::Constant { owner, name } => format!("{}.{}", owner.text, name.text),
        Kind::Operation { effect, name, .. } => format!("call {}.{}", effect.text, name.text),
    };
    let parts: Vec<String> = e.parts().into_iter().map(as_written).collect();
    format!("{head}({})", parts.join(", "))
}

impl<'a> Checker<'a> {
    /// What is at `span` is made for each item of a list, so nothing is known
    /// of it as a place (`is_place`).
    pub(super) fn no_place(&mut self, path: &str, span: Span) {
        self.no_places.insert((path.to_string(), span), ());
    }

    /// `typed`, what `e` is, with a run form that stands for its own where it
    /// has none as its body is checked for every type, with nothing reported. It is a call of a function that is
    /// not there, with all that `e` reads: the same one for what is written
    /// alike, is of one type and calls the same functions.
    pub(super) fn unmade(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        typed: Typed,
    ) -> Typed {
        if self.witnessing.is_none() {
            return typed;
        }
        let Some(ty) = &typed.ty else {
            return typed;
        };
        if let Some(made) = &typed.expr {
            if !is_place(made) {
                self.no_place(scope.path, e.span);
            }
            return typed;
        }
        let noted = self.noted(scope.path, e.span);
        let called: Vec<_> = noted.choices.iter().map(|(_, called)| called).collect();
        // Where the one that is made would be no place, it is like no other.
        let alone = (!noted.no_places.is_empty()).then_some(e.span);
        let is = format!("{ty:?} {called:?} {alone:?} {}", as_written(e));
        let mut names = Vec::new();
        names_read(e, &mut names);
        names.retain(|name| scope.named(name).is_some());
        let place = self.asked.take();
        let args: Option<Vec<Expr>> = (names.into_iter())
            .map(|name| {
                let kind = ValueExprKind::Name(name.to_string());
                let name = ValueExpr { kind, span: e.span };
                self.infer(cx, scope, &name, true).expr
            })
            .collect();
        self.asked = place;
        let Some(mut args) = args else {
            return typed;
        };
        // What a rule reads of its own by a name alone.
        args.extend(scope.acting.as_ref().map(|acting| acting.own.clone()));
        let at = (self.unmade.iter().position(|of| *of == is)).unwrap_or_else(|| {
            self.unmade.push(is);
            self.unmade.len() - 1
        });
        let call = Expr::Call {
            function: usize::MAX - at,
            args,
        };
        Typed {
            expr: Some(call),
            ..typed
        }
    }
}
