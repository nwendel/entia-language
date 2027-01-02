//! Functions as they are written where a value is expected (SPEC.md
//! §7.39.2, §7.39.3): a lambda, or the name of a function. What each is as a
//! value is in `kept`.

use super::fitting::Route;
use super::kept::Written;
use super::{Cx, Given, Scope, Typed, ty_text};
use crate::Checker;
use crate::core::Ty;
use crate::run::{Expr, FnStmt};
use entia_diagnostics::{Code, Diagnostic, OTHER, Span};
use entia_syntax::ast::{Name, ValueExpr, ValueExprKind};
use std::collections::HashMap;

/// A function that is given by its name through a call of it: made once for
/// its name and the type it is given as, so that it is one function wherever
/// it is named (SPEC.md §7.50.8).
#[derive(Debug, Clone)]
pub(crate) struct NamedFunction {
    name: String,
    /// What the name names in the file ([`Checker::named_in`]).
    names: (Vec<String>, bool),
    ty: Ty,
    /// Which of them is meant in the body of a generic function (SPEC.md §7.22.3).
    decided: Option<String>,
    pub(super) given: Given,
    /// Which function was picked, for the names a file uses (§1.5.3).
    chose: Vec<(String, String)>,
    /// The function that it calls, and how that is read as `ty`.
    pub(super) written: Written,
    pub(super) route: Route,
}

impl<'a> Checker<'a> {
    /// Whether `e` is a function written here: a lambda, a parameter that
    /// takes a function, or the name of a function, which no parameter, `let`
    /// or field hides.
    pub(super) fn writes_function(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
    ) -> bool {
        match &e.ungrouped().kind {
            ValueExprKind::Lambda { .. } => true,
            ValueExprKind::Name(name) => {
                scope.named(name).is_none()
                    && (scope.function(name).is_some()
                        || !self.reads_own(scope, name) && self.names_function(cx, name))
            }
            _ => false,
        }
    }

    /// What a call of `name` gives where that names a value which is a function.
    pub(super) fn named_function(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &Name,
    ) -> Option<Ty> {
        scope.named(&name.text)?;
        match self.peek(cx, scope, &super::named(name))?.plain() {
            Ty::Function { result, .. } => Some((**result).clone()),
            _ => None,
        }
    }

    /// Whether the program, the standard library or the limit of a type
    /// parameter has a function `name`.
    fn names_function(&self, cx: &Cx<'_, 'a>, name: &str) -> bool {
        name.starts_with(char::is_lowercase)
            && (self.limit_asks(name)
                || cx.signatures.contains_key(name)
                || cx.overloads.contains_key(name)
                || cx.broken.contains(name)
                || self.library.is_function(name)
                || self.library.of_list(name))
    }

    /// The type of a function written here, where it says it itself: a lambda
    /// with the types of its names, a function that is the only one of its
    /// name and has no type parameters.
    pub(super) fn function_seen(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
    ) -> Option<Ty> {
        if !self.writes_function(cx, scope, e) {
            return None;
        }
        match &e.ungrouped().kind {
            ValueExprKind::Lambda { params, body, .. } => {
                let types = (params.iter())
                    .map(|(_, ty)| self.resolve(ty.as_ref()?))
                    .collect::<Option<Vec<Ty>>>()?;
                let result = self.in_lambda(scope, e.ungrouped(), &types, |inner| {
                    self.alone(cx, inner, body)
                });
                let result = Box::new(result?);
                Some(Ty::Function {
                    params: types,
                    result,
                })
            }
            ValueExprKind::Name(name) => {
                if let Some(parameter) = scope.function(name) {
                    return Some(Ty::Function {
                        params: parameter.params.clone(),
                        result: Box::new(parameter.result.clone()),
                    });
                }
                // Of what a limit asks for, the place says for which type.
                if self.limit_asks(name) {
                    return None;
                }
                let signature = match self.named_in(cx, scope.path, name) {
                    // What `standard` provides is known like one with a body.
                    (keys, true) if keys.is_empty() => return self.library.only_function(name),
                    (keys, false) if keys.len() == 1 => cx.signatures.get(keys[0])?,
                    _ => return None,
                };
                if !signature.type_parameters.is_empty() {
                    return None;
                }
                Some(Ty::Function {
                    params: signature.params.iter().cloned().collect::<Option<_>>()?,
                    result: Box::new(signature.result.clone()?),
                })
            }
            _ => None,
        }
    }

    /// Whether `e` is the name of a declared function, not of a parameter that
    /// takes one.
    fn names_declared(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> bool {
        matches!(&e.ungrouped().kind, ValueExprKind::Name(name)
            if scope.function(name).is_none() && self.writes_function(cx, scope, e))
    }

    /// The type of the function `name` where it is given values of `params`.
    pub(super) fn named_gives(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &str,
        span: Span,
        params: &[Ty],
    ) -> Option<Ty> {
        let (names, call) = call_of_name(name, params.len(), span);
        let mut inner = scope.clone();
        for (name, ty) in names.iter().zip(params) {
            inner.lets.push((name.text.as_str(), Some(ty.clone())));
        }
        Some(Ty::Function {
            params: params.to_vec(),
            result: Box::new(self.peek(cx, &inner, &call)?),
        })
    }

    /// Whether `e` is a function of the type `asked`: a lambda, a name, or an
    /// expression that gives one. `open` says whether a type leaves a type
    /// parameter open, `through` whether a function by its name may be one
    /// through a call of it.
    pub(super) fn function_fits(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        asked: &Ty,
        open: &dyn Fn(&Ty) -> bool,
        through: bool,
    ) -> bool {
        let Ty::Function { params, result } = asked else {
            return false;
        };
        if let ValueExprKind::Lambda { params: names, .. } = &e.ungrouped().kind {
            return names.len() == params.len()
                && (names.iter().zip(params)).all(|((_, written), param)| {
                    let written = written.as_ref().and_then(|ty| self.resolve(ty));
                    open(param)
                        || written.is_none_or(|written| {
                            written == *param || through && self.fits_as_held(param, &written)
                        })
                });
        }
        match self.peek(cx, scope, e).map(|ty| ty.plain().clone()) {
            Some(Ty::Function {
                params: own,
                result: gives,
            }) => {
                // What calls a function by its name is proved for each
                // argument; a value that is one was made before.
                let proved = self.names_declared(cx, scope, e);
                let read_as = |found: &Ty, target: &Ty| {
                    through
                        && match proved {
                            true => self.becomes(found, target),
                            false => self.fits_as_held(found, target),
                        }
                };
                own.len() == params.len()
                    && (own.iter().zip(params))
                        .all(|(own, param)| open(param) || own == param || read_as(param, own))
                    && (open(result) || gives == *result || read_as(&gives, result))
            }
            Some(_) => false,
            None => self.writes_function(cx, scope, e),
        }
    }

    /// A function written where the place does not say its type.
    pub(super) fn function_alone(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        quiet: bool,
    ) -> Typed {
        if let Some(ty) = self.function_seen(cx, scope, e) {
            let place = Name {
                text: ty_text(&ty),
                span: e.span,
            };
            return self.kept_value(cx, scope, &place, e, &ty);
        }
        if quiet {
            return Typed::failed();
        }
        let before = self.out.len();
        let (what, message) = match &e.ungrouped().kind {
            ValueExprKind::Lambda { params, body, .. } => {
                let mut inner = scope.clone();
                let mut said = true;
                for (name, written) in params {
                    if let Some(written) = written {
                        self.type_ref(scope.path, written);
                    }
                    let ty = written.as_ref().and_then(|ty| self.resolve(ty));
                    said &= ty.is_some();
                    inner.lets.push((name.text.as_str(), ty));
                }
                if said {
                    self.infer(cx, &inner, body, false);
                }
                (
                    "lambda".to_string(),
                    "nothing here says the types of this lambda; write them at its names \
                     (`lambda n: Int => n + 1`) or give the place a type (`let f: \
                     function(Int): Int := ...`)"
                        .to_string(),
                )
            }
            _ => {
                let name = match &e.ungrouped().kind {
                    ValueExprKind::Name(name) => name.clone(),
                    _ => String::new(),
                };
                if cx.broken.contains(name.as_str()) {
                    return Typed::failed();
                }
                (
                    name.clone(),
                    format!(
                        "nothing here says for which types `{name}` is meant; give the place \
                         the function type that is meant (`let f: function(...): ... := {name}`)"
                    ),
                )
            }
        };
        if self.out.len() == before {
            self.report(
                Diagnostic::new(Code::TypeNotKnown, scope.path, e.span, message).with_found(what),
            );
        }
        Typed::failed()
    }

    /// A function by its name that is given as a call of it (SPEC.md §7.39.3):
    /// one with type parameters, of the standard library, that takes a
    /// function itself, for other types than those asked, or that states
    /// `requires`, which the call must keep.
    pub(super) fn function_named(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &str,
        span: Span,
        asked: &Ty,
        make: bool,
    ) -> Option<(Given, Vec<Expr>)> {
        let Ty::Function { params, result } = asked else {
            return None;
        };
        let (keys, provided) = self.named_in(cx, scope.path, name);
        let own = !provided && keys.iter().any(|key| key.ends_with(OTHER));
        let meant = (keys.into_iter().map(str::to_string).collect(), provided);
        let used = (scope.path.to_string(), span, name.to_string());
        let decided = (self.decided.get(&used))
            .filter(|_| !self.type_parameters.is_empty())
            .map(|key| key.to_string());
        let known = (self.named_functions.iter())
            .find(|f| f.name == name && f.names == meant && f.ty == *asked && f.decided == decided);
        if let Some(known) = known {
            let (given, chose) = (known.given.clone(), known.chose.clone());
            self.names_at(given.function, scope.path, span, make);
            for (used, key) in chose {
                self.chose(scope.path, span, &used, &key);
            }
            return make.then_some((given, Vec::new()));
        }
        let (names, call) = call_of_name(name, params.len(), span);
        let lambda = ValueExpr {
            kind: ValueExprKind::Lambda {
                params: names.into_iter().map(|name| (name, None)).collect(),
                arrow: span,
                body: Box::new(call),
            },
            span,
        };
        // Nothing of the place is read in it.
        let nowhere = Scope {
            path: scope.path,
            names: scope.names,
            params: Vec::new(),
            lets: Vec::new(),
            vars: Default::default(),
            known: Default::default(),
            tried: Default::default(),
            fields: None,
            acting: None,
            functions: Vec::new(),
        };
        let place = Name {
            text: ty_text(asked),
            span,
        };
        let types: Vec<String> = params.iter().map(Ty::text).collect();
        // One of the program that a library has too is known as elsewhere.
        let mark = if own {
            OTHER.to_string()
        } else {
            String::new()
        };
        let types = types.join(", ");
        let mut run = format!("{name}{mark}({types})");
        // Another one of that name for these types, meant elsewhere.
        if let Some(key) = &decided
            && self.named_functions.iter().any(|f| f.given.name == run)
        {
            run = format!("{key}{mark}({types})");
        }
        let outer = self.run_name.replace(run.clone());
        let made = self.function_argument(cx, &nowhere, &place, &lambda, params, result, make);
        self.run_name = outer;
        let (mut given, exprs) = made?;
        // It is named as the function, not as a lambda.
        let instance = &mut self.instances[given.function - self.instance_base];
        instance.name = run.clone();
        if let Some(made) = &mut instance.made {
            made.name = run.clone();
        }
        given.name = run;
        self.names_at(given.function, scope.path, span, make);
        let chose = self.choices.get(&(scope.path.to_string(), span));
        let chose = chose.cloned().unwrap_or_default();
        let (written, route) = self.called_by(cx, name, provided, &given, asked);
        self.named_functions.push(NamedFunction {
            written,
            route,
            name: name.to_string(),
            names: meant,
            ty: asked.clone(),
            decided,
            given: given.clone(),
            chose,
        });
        Some((given, exprs))
    }

    /// The function `function` is given by its name at `span` of the file `path`.
    fn names_at(&mut self, function: usize, path: &str, span: Span, make: bool) {
        let at = (function, path.to_string(), span);
        if make && !self.named_at.contains(&at) {
            self.named_at.push(at);
        }
    }

    /// The function that `given` calls, made for the name `name` given as an
    /// `asked`, and how it is read as that: the same for each type it is given
    /// as (SPEC.md §7.50.8).
    fn called_by(
        &self,
        cx: &Cx<'_, 'a>,
        name: &str,
        provided: bool,
        given: &Given,
        asked: &Ty,
    ) -> (Written, Route) {
        let made = self.instances[given.function - self.instance_base]
            .made
            .as_ref();
        let Some([FnStmt::Return(body)]) = made.map(|made| &made.body[..]) else {
            return (Written::Run(given.function), Route::Same);
        };
        let (written, own) = match called_in(body) {
            Some(function) => (Written::Run(function), self.type_of_run(cx, function)),
            // One that the compiler provides, for its own types only.
            None => match self.library.only_function(name).filter(|_| provided) {
                Some(own) => (Written::Provided(name.to_string()), Some(own)),
                None => return (Written::Run(given.function), Route::Same),
            },
        };
        let route = own.and_then(|own| self.route(&own, asked));
        (written, route.unwrap_or_else(|| Route::By(asked.clone())))
    }

    /// The type of the function of the run form with this index, as one that is
    /// given.
    fn type_of_run(&self, cx: &Cx<'_, 'a>, function: usize) -> Option<Ty> {
        let instance = (function.checked_sub(self.instance_base)).map(|k| &self.instances[k]);
        let signature = match instance {
            Some(instance) => cx.signatures.get(instance.generic.as_str())?,
            None => (cx.signatures.values()).find(|s| s.index == function)?,
        };
        let types = instance.map_or(&[][..], |instance| &instance.types[..]);
        let names = signature
            .type_parameters
            .iter()
            .map(|(name, _)| name.clone());
        let bound: HashMap<String, Ty> = names.zip(types.iter().cloned()).collect();
        let params = (signature.params.iter())
            .map(|p| Some(self.stands_for(p.as_ref()?, &bound)))
            .collect::<Option<Vec<Ty>>>()?;
        let result = Box::new(self.stands_for(signature.result.as_ref()?, &bound));
        Some(Ty::Function { params, result })
    }
}

/// The function of the run form that this is a call of, whatever is made of
/// what it gives.
fn called_in(body: &Expr) -> Option<usize> {
    match body {
        Expr::Call { function, .. } => Some(*function),
        Expr::At { of, .. }
        | Expr::Field { of, .. }
        | Expr::Case { of, .. }
        | Expr::Some(of)
        | Expr::Once { of, .. }
        | Expr::ListMap { of, .. }
        | Expr::Shape { of, .. } => called_in(of),
        _ => None,
    }
}

/// `name(argument1, argument2)`, and the names in it.
fn call_of_name(name: &str, count: usize, span: Span) -> (Vec<Name>, ValueExpr) {
    let names: Vec<Name> = (1..=count)
        .map(|k| Name {
            text: format!("argument{k}"),
            span,
        })
        .collect();
    let args = (names.iter())
        .map(|name| ValueExpr {
            kind: ValueExprKind::Name(name.text.clone()),
            span,
        })
        .collect();
    let name = Name {
        text: name.to_string(),
        span,
    };
    let call = ValueExpr {
        kind: ValueExprKind::Call {
            name,
            args,
            close: span,
        },
        span,
    };
    (names, call)
}
