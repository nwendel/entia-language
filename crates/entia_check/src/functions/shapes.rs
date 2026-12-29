//! Shapes that ask for operators and functions, and type parameters limited
//! by them (SPEC.md §7.24): what fits a shape, what the body of a function
//! may do with such a type parameter, the operators the standard library
//! writes once for a shape, and the proof that an
//! operator of the program agrees with them.

use super::is_constant;
use super::limits::{Owner, kind_of_shape};
use super::meant::{Asked, Meant};
use super::{Cx, OperatorUse, Parameters, Scope, Typed, flexible, natural, operator_text, ty_text};
use crate::Checker;
use crate::core::Ty;
use crate::generics::substitute;
use crate::standard::{CONSTANTS_OF, Template};
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{
    BinaryOp, Decl, Field, Function, Name, ShapeSignature, TypeRef, UnaryOp, ValueExpr,
    ValueExprKind, called_name, operator_word,
};
use std::collections::HashMap;

/// How deep a fit may look through operators that are written once for a
/// shape, which ask for a fit of their own.
const DEPTH: usize = 4;

/// An operator or a function found for some types.
pub(super) struct Found {
    pub(super) result: Option<Ty>,
    /// It states `requires`, which a shape cannot ask for.
    pub(super) requires: bool,
}

/// The expression of an operator: `a > b` for `>` on `a` and `b`.
pub(super) fn operator_expr(symbol: &str, operands: Vec<ValueExpr>, span: Span) -> ValueExpr {
    let mut operands = operands.into_iter();
    let kind = match (symbol, operands.len()) {
        ("not", 1) | ("-", 1) => ValueExprKind::Unary {
            op: match symbol {
                "not" => UnaryOp::Not,
                _ => UnaryOp::Neg,
            },
            op_span: span,
            of: Box::new(operands.next().expect("one operand")),
        },
        _ => {
            let op = match symbol {
                "+" => BinaryOp::Add,
                "-" => BinaryOp::Sub,
                "*" => BinaryOp::Mul,
                "<" => BinaryOp::Less,
                "<=" => BinaryOp::LessEqual,
                ">" => BinaryOp::Greater,
                ">=" => BinaryOp::GreaterEqual,
                "and" => BinaryOp::And,
                "or" => BinaryOp::Or,
                "implies" => BinaryOp::Implies,
                "=" => BinaryOp::Equal,
                _ => BinaryOp::NotEqual,
            };
            ValueExprKind::Binary {
                op,
                op_span: span,
                left: Box::new(operands.next().expect("two operands")),
                right: Box::new(operands.next().expect("two operands")),
            }
        }
    };
    ValueExpr { kind, span }
}

fn name_expr(name: &str, span: Span) -> ValueExpr {
    ValueExpr {
        kind: ValueExprKind::Name(name.to_string()),
        span,
    }
}

/// Where nothing is written.
fn nowhere() -> Span {
    let first = entia_diagnostics::Position { line: 1, column: 1 };
    Span {
        start: first,
        end: first,
    }
}

/// Parameters of these names and types.
fn named<'s>(names: &'s [String], types: &[Ty]) -> Vec<(&'s str, Option<Ty>)> {
    let names = names.iter().map(String::as_str);
    names.zip(types.iter().cloned().map(Some)).collect()
}

/// Names for parameters that no program can write.
fn stand_ins(count: usize) -> Vec<String> {
    (0..count).map(|k| format!("<{k}>")).collect()
}

/// A scope with nothing but these parameters.
fn parameters_scope<'s>(path: &'s str, params: Vec<(&'s str, Option<Ty>)>) -> Scope<'s> {
    Scope {
        path,
        names: "a parameter of the operator",
        params,
        lets: Vec::new(),
        vars: Default::default(),
        known: Default::default(),
        tried: Default::default(),
        fields: None,
        acting: None,
        functions: Vec::new(),
    }
}

/// The operator that the body of one written once uses on its parameters, and
/// which of them its operands are: `<` and 1, 0 in `not (b < a)`.
fn used_in(template: &Template) -> Option<(&'static str, Vec<usize>)> {
    let mut e = template.expr.ungrouped();
    loop {
        let (symbol, _, operands) = super::operator_use(e)?;
        let named = |e: &&ValueExpr| match &e.ungrouped().kind {
            ValueExprKind::Name(name) => template.params.iter().position(|p| p == name),
            _ => None,
        };
        if let Some(order) = operands.iter().map(named).collect() {
            return Some((symbol, order));
        }
        let [inner] = operands[..] else {
            return None;
        };
        e = inner.ungrouped();
    }
}

/// The type parameter of a shape: what stands for the type that fits it
/// (SPEC.md §7.24.1).
fn stand_in(shape: &Decl) -> Option<&str> {
    shape.type_parameters.first().map(|t| t.name.text.as_str())
}

pub(super) fn mentions(ty: &TypeRef, stand_in: &str) -> bool {
    ty.name.text == stand_in || ty.args.iter().flatten().any(|t| mentions(t, stand_in))
}

/// What a shape asks for, as a message names it.
fn asked_text(signature: &ShapeSignature) -> String {
    match signature.operator {
        true => format!("`{}`", signature.name.text),
        false => format!("the function `{}`", signature.name.text),
    }
}

impl<'a> Checker<'a> {
    /// What §7.24.1 asks of the operators and functions of a shape, and §7.42.5 of
    /// its constants.
    pub(crate) fn shape_signatures(&mut self, path: &'a str, decl: &'a Decl) {
        let entered = self.shape_type_parameters(path, decl);
        let stand_in = stand_in(decl);
        if entered {
            // Known by its limit in what the shape asks for, as in the
            // body of a function.
            self.enter_value_type_parameters(path, decl);
            self.held_in_values.clear();
        }
        for signature in &decl.signatures {
            let count = signature.params.len();
            if signature.operator {
                let symbol = signature.name.text.as_str();
                if operator_word(symbol).is_none() {
                    self.report(
                        Diagnostic::new(
                            Code::UnknownOperator,
                            path,
                            signature.name.span,
                            format!(
                                "`{symbol}` is not an operator a shape can ask for; write one \
                                 of + - * < <= > >= not and or implies"
                            ),
                        )
                        .with_found(symbol.to_string()),
                    );
                    continue;
                }
                let (fits, takes) = match symbol {
                    "not" => (count == 1, "1"),
                    "-" => (count == 1 || count == 2, "1 or 2"),
                    _ => (count == 2, "2"),
                };
                if !fits {
                    self.report(
                        Diagnostic::new(
                            Code::OperatorParameters,
                            path,
                            signature.name.span,
                            format!("`{symbol}` has {takes} operand(s); found {count}"),
                        )
                        .with_expected(takes)
                        .with_found(count.to_string()),
                    );
                    continue;
                }
            }
            if let Some(stand_in) = stand_in
                && !signature.params.iter().any(|p| mentions(&p.ty, stand_in))
            {
                self.report(
                    Diagnostic::new(
                        Code::WithoutTypeParameter,
                        path,
                        signature.name.span,
                        format!(
                            "{} takes no parameter with `{stand_in}` in its type, so it says nothing \
                             about the type that fits the shape",
                            asked_text(signature)
                        ),
                    )
                    .with_expected(format!("a parameter `name: {stand_in}`"))
                    .with_found(signature.name.text.clone()),
                );
            }
            for ty in signature
                .params
                .iter()
                .map(|p| &p.ty)
                .chain([&signature.result])
            {
                // The type parameter was reported.
                if !entered && stand_in.is_some_and(|s| mentions(ty, s)) {
                    continue;
                }
                self.type_ref(path, ty);
                self.line_type_use(path, ty, false, false);
                self.aggregate_type_use(path, ty, false);
            }
        }
        self.shape_constants(path, decl, entered);
        if entered {
            self.leave_value_type_parameters(decl);
        }
    }

    /// What §7.24.1 asks of the type parameter of a shape: one, with a name
    /// of its own and the limit `Type` or `Value`, exactly when the shape
    /// asks for an operator or a function. `true` when it has one that is right.
    fn shape_type_parameters(&mut self, path: &str, decl: &Decl) -> bool {
        let Some(first) = decl.type_parameters.first() else {
            if let (Some(name), Some(signature)) = (&decl.name, decl.signatures.first()) {
                self.report(
                    Diagnostic::new(
                        Code::WithoutTypeParameter,
                        path,
                        name.span,
                        format!(
                            "the shape asks for {}, but has no type parameter to stand for \
                             the type that fits it",
                            asked_text(signature)
                        ),
                    )
                    .with_expected(format!("`shape {}<Item: Type>`", name.text))
                    .with_found(name.text.clone()),
                );
            }
            return false;
        };
        let name = first.name.text.as_str();
        let mut problems = Vec::new();
        if decl.signatures.is_empty() && decl.constants.is_empty() {
            problems.push((
                Code::TypeParameterNotInParameters,
                first.name.span,
                format!(
                    "the shape asks for no operator, function or constant, so nothing says \
                     what `{name}` stands for"
                ),
                name.to_string(),
            ));
        }
        if self.names().sees_upper(path, name) {
            problems.push((
                Code::DuplicateDeclaration,
                first.name.span,
                format!(
                    "`{name}` is already the name of a type; a type parameter needs a name of \
                     its own"
                ),
                name.to_string(),
            ));
        }
        problems.extend(self.limit_problem(first, Owner::Shape));
        if let Some(second) = decl.type_parameters.get(1) {
            problems.push((
                Code::NotYetSupported,
                second.name.span,
                "a shape has one type parameter, which stands for the type that fits it"
                    .to_string(),
                "shape with several type parameters".to_string(),
            ));
        }
        let right = problems.is_empty();
        for (code, span, message, found) in problems {
            self.report(Diagnostic::new(code, path, span, message).with_found(found));
        }
        right
    }

    /// The shape of this name, of the program or of the standard library;
    /// not a type parameter.
    pub(super) fn shape_decl(&self, name: &str) -> Option<&'a Decl> {
        if self.limits.contains_key(name) {
            return None;
        }
        match self.declared.get(name) {
            Some(declared) if declared.kind == entia_syntax::ast::DeclKind::Shape => {
                Some(declared.decl)
            }
            Some(_) => None,
            None => self.library.shape(name),
        }
    }

    /// Whether this shape asks for operators or functions: then it is
    /// only a limit of a type parameter (SPEC.md §7.24.2).
    pub(super) fn asks(&self, name: &str) -> bool {
        self.shape_decl(name)
            .is_some_and(|decl| !decl.signatures.is_empty())
    }

    /// A type of what `shape` asks for, with `this` for its type parameter.
    pub(super) fn with_stand_in(&self, shape: &Decl, ty: &TypeRef, this: &Ty) -> Option<Ty> {
        let Some(of) = stand_in(shape).filter(|of| mentions(ty, of)) else {
            return self.resolve(ty);
        };
        // Under a name that no type has: the program may have one of this name,
        // which the shape does not see.
        let own = TypeRef {
            name: Name {
                text: format!("<{of}>"),
                span: ty.name.span,
            },
            args: None,
        };
        let bound = HashMap::from([(own.name.text.clone(), this.clone())]);
        let pattern = self.pattern_ty(&substitute(ty, &[(of, &own)]))?;
        Some(self.stands_for(&pattern, &bound))
    }

    /// Why `ty` does not fit the shape: one line for each field, operator
    /// or function it lacks (SPEC.md §7.24.3). Empty when it fits.
    pub(super) fn misfit(
        &self,
        cx: &Cx<'_, 'a>,
        ty: &Ty,
        shape: &Decl,
        depth: usize,
    ) -> Vec<String> {
        let mut problems = Vec::new();
        if depth > DEPTH {
            problems.push("finding what it has goes too deep".to_string());
            return problems;
        }
        // What fits a shape is within the limit of its own type parameter.
        if let Some(why) = self.kind_miss(ty, kind_of_shape(shape)) {
            problems.push(why);
            return problems;
        }
        let fields = match ty.plain() {
            Ty::ValueRef(name) => self.declared.get(name.as_str()).map(|d| &d.decl.fields),
            _ => None,
        };
        // Nothing is proved of a type, so its fields fit without a proof.
        let fields = fields.map_or(&[][..], |f| &f[..]);
        problems.extend(self.field_misses(fields, &shape.fields, |have, want| {
            self.fits_as_held(have, want)
        }));
        for signature in &shape.signatures {
            let Some(types) = signature
                .params
                .iter()
                .map(|p| self.with_stand_in(shape, &p.ty, ty))
                .collect::<Option<Vec<Ty>>>()
            else {
                continue;
            };
            let wanted = self.with_stand_in(shape, &signature.result, ty);
            let found = match signature.operator {
                true => self.find_operator(cx, &signature.name.text, &types, depth),
                false => self.find_function(cx, &signature.name.text, &types, depth),
            };
            let what = match signature.operator {
                true => operator_text(
                    &signature.name.text,
                    &types
                        .iter()
                        .map(|t| format!("`{}`", ty_text(t)))
                        .collect::<Vec<_>>(),
                ),
                false => format!(
                    "the function `{}` for {}",
                    signature.name.text,
                    types
                        .iter()
                        .map(|t| format!("`{}`", ty_text(t)))
                        .collect::<Vec<_>>()
                        .join(" and ")
                ),
            };
            match found {
                None => problems.push(format!("it has no {}", what.trim_start_matches("the "))),
                Some(found) if !self.gives(found.result.as_ref(), wanted.as_ref()) => problems
                    .push(format!(
                        "its {} gives `{}`, not `{}`",
                        what.trim_start_matches("the "),
                        found.result.as_ref().map(ty_text).unwrap_or_default(),
                        wanted.as_ref().map(ty_text).unwrap_or_default()
                    )),
                Some(found) if found.requires => problems.push(format!(
                    "its {} states `requires`, and the shape does not",
                    what.trim_start_matches("the ")
                )),
                Some(_) => {}
            }
        }
        // The constants it asks for (SPEC.md §7.42.5): `Int.zero` for
        // `constant Item.zero: Item`, or one the limit of a type parameter
        // asks for.
        for constant in &shape.constants {
            let wanted = self.with_stand_in(shape, &constant.ty, ty);
            let full = format!("{}.{}", ty_text(ty), constant.name.text);
            let have = match ty.plain() {
                Ty::ValueRef(type_parameter) if self.shape_limits.contains_key(type_parameter) => {
                    let limit = self.shape_limits[type_parameter];
                    limit
                        .constants
                        .iter()
                        .find(|c| c.name.text == constant.name.text)
                        .map(|c| self.with_stand_in(limit, &c.ty, ty))
                }
                _ => cx.signatures.get(full.as_str()).map(|s| s.result.clone()),
            };
            match have {
                None => problems.push(format!("it has no constant `{full}`")),
                Some(have) if !self.gives(have.as_ref(), wanted.as_ref()) => {
                    problems.push(format!(
                        "its constant `{full}` is `{}`, not `{}`",
                        have.as_ref().map(ty_text).unwrap_or_default(),
                        wanted.as_ref().map(ty_text).unwrap_or_default()
                    ))
                }
                Some(_) => {}
            }
        }
        problems
    }

    /// Whether what gives a `found` gives the `asked` of a shape, where the two
    /// are known: nothing is proved of it for a type.
    fn gives(&self, found: Option<&Ty>, asked: Option<&Ty>) -> bool {
        match (found, asked) {
            (Some(found), Some(asked)) => self.fits_as_held(found, asked),
            _ => found.is_none(),
        }
    }

    /// What a type parameter's shape says of `symbol` or of a function for
    /// these types: its type parameter is the type parameter of the function.
    pub(super) fn asked_of_limit(&self, operator: bool, name: &str, types: &[Ty]) -> Option<Found> {
        for ty in types {
            let Ty::ValueRef(type_parameter) = ty.plain() else {
                continue;
            };
            let mut all = self.asked_by(type_parameter, operator, name, types.len());
            let very = |asked: &Asked| {
                (asked.params.iter().zip(types)).all(|(p, t)| p.erased() == t.erased())
            };
            let wider = |asked: &Asked| {
                (asked.params.iter().zip(types)).all(|(p, t)| self.fits_as_held(t, p))
            };
            let found = (all.iter().position(very)).or_else(|| all.iter().position(wider));
            if let Some(k) = found {
                return Some(Found {
                    result: all.swap_remove(k).result,
                    requires: false,
                });
            }
        }
        None
    }

    /// What the shape that limits `type_parameter` asks for under this name with
    /// `count` parameters, for the type parameter.
    fn asked_by(
        &self,
        type_parameter: &str,
        operator: bool,
        name: &str,
        count: usize,
    ) -> Vec<Asked> {
        let Some(shape) = self.shape_limits.get(type_parameter) else {
            return Vec::new();
        };
        let this = Ty::ValueRef(type_parameter.to_string());
        (shape.signatures.iter())
            .filter(|s| s.operator == operator && s.name.text == name && s.params.len() == count)
            .filter_map(|signature| {
                let params = (signature.params.iter())
                    .map(|p| self.with_stand_in(shape, &p.ty, &this))
                    .collect::<Option<Vec<Ty>>>()?;
                Some(Asked {
                    params,
                    result: self.with_stand_in(shape, &signature.result, &this),
                })
            })
            .collect()
    }

    /// The operator `symbol` for operands of these types: of a type
    /// parameter's shape, of the program, of the standard library for these
    /// types, or written once for a shape they fit.
    pub(super) fn find_operator(
        &self,
        cx: &Cx<'_, 'a>,
        symbol: &str,
        types: &[Ty],
        depth: usize,
    ) -> Option<Found> {
        let plain: Vec<Ty> = types.iter().map(Ty::erased).collect();
        if let Some(found) = self.asked_of_limit(true, symbol, types) {
            return Some(found);
        }
        // What fits a shape does so in every file: what a library has for
        // these types comes first (SPEC.md §7.24.3).
        if let Some(found) =
            self.declared_for(cx, symbol, types, depth, &|key| self.of_library(key))
        {
            return Some(found);
        }
        if let Some((result, _)) = self.library.operator(symbol, &plain) {
            match self.refined_for(cx, symbol, types) {
                Meant::One(key) => return self.declared_as(cx, key, types, depth, false),
                Meant::Several(_) => return None,
                Meant::None => {}
            }
            // It goes with the library's `<` (SPEC.md §7.24.4).
            let less = (self.turned(symbol, types))
                .map(|(_, uses, turned)| self.refined_for(cx, uses, &turned));
            if matches!(less, None | Some(Meant::None)) {
                return Some(Found {
                    result: Some(result),
                    requires: false,
                });
            }
        } else if let Some(found) =
            self.declared_for(cx, symbol, types, depth, &|key| !self.of_library(key))
        {
            return Some(found);
        } else if let Some(key) = self.wider_for(cx, symbol, types) {
            return self.declared_as_wider(cx, key, types);
        }
        // Written once for a shape: there where what its body uses is.
        if depth > DEPTH {
            return None;
        }
        let (_, result, template) = self.library.of_shape(symbol, plain.len()).next()?;
        let (uses, order) = used_in(template)?;
        let turned: Vec<Ty> = order.iter().map(|k| types[*k].clone()).collect();
        let found = self.find_operator(cx, uses, &turned, depth + 1)?;
        (found.result.as_ref()?.erased() == Ty::Bool).then(|| Found {
            result: Some(result.clone()),
            requires: found.requires,
        })
    }

    /// The function `name` for arguments of these types: of the program
    /// (one of several of that name, SPEC.md §7.24.5), of the standard
    /// library, or of a type parameter's shape.
    pub(super) fn find_function(
        &self,
        cx: &Cx<'_, 'a>,
        name: &str,
        types: &[Ty],
        depth: usize,
    ) -> Option<Found> {
        if let Some(found) = self.asked_of_limit(false, name, types) {
            return Some(found);
        }
        let library = |key: &str| self.of_library(key);
        (self.declared_for(cx, name, types, depth, &library))
            .or_else(|| self.declared_for(cx, name, types, depth, &|key| !library(key)))
            .or_else(|| self.declared_as_wider(cx, self.wider_for(cx, name, types)?, types))
    }

    /// The function or operator of the program that is meant for arguments of
    /// these types where none is for the very types: one that takes each as what it
    /// becomes without a proof, as a `<` of two `Payment`s takes two `Card`s (SPEC.md
    /// §7.24.3).
    fn wider_for(&self, cx: &Cx<'_, 'a>, name: &str, types: &[Ty]) -> Option<&'a str> {
        // The limits of one with type parameters may ask for another.
        let depth = self.wider_depth.get();
        if depth >= DEPTH {
            return None;
        }
        self.wider_depth.set(depth + 1);
        let found = self.wider_within(cx, name, types);
        self.wider_depth.set(depth);
        found
    }

    fn wider_within(&self, cx: &Cx<'_, 'a>, name: &str, types: &[Ty]) -> Option<&'a str> {
        let names = stand_ins(types.len());
        let scope = parameters_scope("", named(&names, types));
        let args: Vec<ValueExpr> = names.iter().map(|n| name_expr(n, nowhere())).collect();
        let args: Vec<&ValueExpr> = args.iter().collect();
        let takes = |key: &&'a str| {
            (self.params_for(cx, &scope, key, &args)).is_some_and(|params| {
                (types.iter().zip(&params)).all(|(ty, param)| self.fits_as_held(ty, param))
            })
        };
        let keys: Vec<&'a str> = (cx.overloads.get(name)?.iter().copied())
            .filter(takes)
            .collect();
        match self.meant_of(cx, &scope, &args, &keys, None, false) {
            Meant::One(key) => Some(key),
            _ => None,
        }
    }

    /// What `key`, which [`Self::wider_for`] found, gives for these types.
    fn declared_as_wider(&self, cx: &Cx<'_, 'a>, key: &'a str, types: &[Ty]) -> Option<Found> {
        let names = stand_ins(types.len());
        let scope = parameters_scope("", named(&names, types));
        let args: Vec<ValueExpr> = names.iter().map(|n| name_expr(n, nowhere())).collect();
        let args: Vec<&ValueExpr> = args.iter().collect();
        Some(Found {
            result: Some(self.given_by(cx, &scope, key, &args)?),
            requires: cx.requires.contains(key),
        })
    }

    /// The function or the operator with a body that `find_function` and
    /// `find_operator` find for these types.
    pub(super) fn key_for(
        &self,
        cx: &Cx<'_, 'a>,
        name: &str,
        types: &[Ty],
        depth: usize,
    ) -> Option<&'a str> {
        let library = |key: &str| self.of_library(key);
        (self.declared_with_key(cx, name, types, depth, &library))
            .or_else(|| {
                let plain: Vec<Ty> = types.iter().map(Ty::erased).collect();
                match self.library.operator(name, &plain) {
                    Some(_) => None,
                    None => self.declared_with_key(cx, name, types, depth, &|key| !library(key)),
                }
            })
            .map(|(key, _)| key)
            .or_else(|| match self.refined_for(cx, name, types) {
                Meant::One(key) => Some(key),
                _ => None,
            })
            .or_else(|| {
                let plain: Vec<Ty> = types.iter().map(Ty::erased).collect();
                (self.library.operator(name, &plain).is_none())
                    .then(|| self.wider_for(cx, name, types))?
            })
    }

    /// The operator of the program for refinements of built-in types that is
    /// meant for operands of these types, whatever file sees it: the closest of
    /// those that they are already of (SPEC.md §7.20.3, §7.24.3).
    fn refined_for(&self, cx: &Cx<'_, 'a>, symbol: &str, types: &[Ty]) -> Meant<'a> {
        let names = stand_ins(types.len());
        let scope = parameters_scope("", named(&names, types));
        let operands: Vec<ValueExpr> = names.iter().map(|n| name_expr(n, nowhere())).collect();
        let operands: Vec<&ValueExpr> = operands.iter().collect();
        let keys: Vec<&'a str> = (cx.overloads.get(symbol).into_iter().flatten().copied())
            .filter(|key| !self.of_library(key))
            .collect();
        match self.meant_refined(cx, &scope, &keys, &operands, None) {
            Meant::One(key) if self.is_for_others(cx, symbol, key, types) => Meant::None,
            meant => meant,
        }
    }

    /// Of the functions named `name`, or of the operators `name`, with a body and
    /// that are `of` what is looked for, the one for arguments of exactly these types: one without type
    /// parameters, or else the closest one with them that they fit.
    fn declared_for(
        &self,
        cx: &Cx<'_, 'a>,
        name: &str,
        types: &[Ty],
        depth: usize,
        of: &dyn Fn(&str) -> bool,
    ) -> Option<Found> {
        (self.declared_with_key(cx, name, types, depth, of)).map(|(_, found)| found)
    }

    fn declared_with_key(
        &self,
        cx: &Cx<'_, 'a>,
        name: &str,
        types: &[Ty],
        depth: usize,
        of: &dyn Fn(&str) -> bool,
    ) -> Option<(&'a str, Found)> {
        // Those for the types as they are come before those for their bases.
        let plain: Vec<Ty> = types.iter().map(Ty::erased).collect();
        let keys: Vec<&'a str> = (cx.overloads.get(name)?.iter().copied())
            .filter(|key| of(key))
            .collect();
        for with_parameters in [false, true] {
            for (types, exact) in [(types, true), (&plain[..], false)] {
                let mut found: Option<(&'a str, Found)> = None;
                for key in keys.iter().copied() {
                    let closer = |other: &str| self.written_closer(cx, key, other);
                    if (cx.signatures.get(key))
                        .is_some_and(|s| s.type_parameters.is_empty() != with_parameters)
                        && (found.as_ref()).is_none_or(|(other, _)| closer(other))
                        && let Some(this) = self.declared_as(cx, key, types, depth, exact)
                    {
                        found = Some((key, this));
                    }
                }
                if found.is_some() {
                    return found;
                }
            }
        }
        None
    }

    /// The function or operator `key`, where it is for arguments of these types:
    /// `exact` for just these, or else for what is as they are.
    fn declared_as(
        &self,
        cx: &Cx<'_, 'a>,
        key: &str,
        types: &[Ty],
        depth: usize,
        exact: bool,
    ) -> Option<Found> {
        let signature = cx.signatures.get(key)?;
        let params: Vec<&Ty> =
            (signature.params.iter().map(Option::as_ref)).collect::<Option<_>>()?;
        let mut bound = HashMap::new();
        let parameters = &signature.type_parameters;
        let fits = params.len() == types.len()
            && (params.iter().zip(types))
                .all(|(p, t)| self.bind(p, t, parameters, &mut bound).is_ok())
            && (params.iter().zip(types)).all(|(p, t)| match self.stands_for(p, &bound) {
                own if exact => own == *t,
                own => self.is_as_asked(&own, t),
            })
            && self.within_limits(cx, signature, &bound, depth);
        fits.then(|| Found {
            result: (signature.result.as_ref()).map(|r| self.stands_for(r, &bound)),
            requires: cx.requires.contains(key),
        })
    }

    /// Of the functions named `name`, the one for arguments of these
    /// types: the function of that name, when there is one, or the one
    /// whose parameters have these types. What the file `path` sees comes first (SPEC.md §1.5.3).
    pub(super) fn overload(
        &self,
        cx: &Cx<'_, 'a>,
        path: &str,
        name: &str,
        types: &[Ty],
    ) -> Option<&'a str> {
        let fits = |key: &&'a str| {
            cx.signatures.get(key).is_some_and(|s| {
                s.type_parameters.is_empty()
                    && s.params.len() == types.len()
                    && s.params
                        .iter()
                        .zip(types)
                        .all(|(p, t)| p.as_ref().is_some_and(|p| p.erased() == t.erased()))
            })
        };
        let found: Vec<&'a str> = (cx.overloads.get(name)?.iter().copied())
            .filter(fits)
            .collect();
        let seen = (found.iter().copied()).find(|key| self.sees(path, key));
        seen.or_else(|| {
            let provided = self.sees_provided(path, name);
            found.first().copied().filter(|_| !provided)
        })
    }

    /// Whether a function or a command of the program is what a call of `name`
    /// with these arguments means, where the standard library has a
    /// function of that name too (SPEC.md §7.24.5); with `asked` the type that
    /// its place asks for.
    pub(super) fn own(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &str,
        args: &[ValueExpr],
        asked: Option<&Ty>,
    ) -> bool {
        self.means_command(scope, name)
            || cx.overloads.contains_key(name) && {
                let args: Vec<&ValueExpr> = args.iter().collect();
                !matches!(self.meant(cx, scope, name, &args, asked), Meant::None)
                    || self.nearly_own(cx, scope, name, &args)
            }
    }

    /// The type that the place of `e`, the expression looked at now, asks for.
    pub(super) fn asked_of(&self, e: &ValueExpr) -> Option<&Ty> {
        (self.asked.as_ref()).and_then(|(of, asked)| (*of == e.span).then_some(asked))
    }

    /// Whether a call of `name` that no function is for is a wrong call of one
    /// that the file sees, not one of a function that the compiler provides
    /// and the file would have to import.
    fn nearly_own(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &str,
        args: &[&ValueExpr],
    ) -> bool {
        let seen = |key: &&'a str| {
            (cx.signatures.get(key)).is_some_and(|s| s.params.len() == args.len())
                && self.sees(scope.path, key)
        };
        !self.sees_provided(scope.path, name)
            && cx.overloads[name].iter().any(seen)
            && !self.fits_provided(cx, scope, name, args, false)
    }

    /// Whether these arguments are for the function `name` that the compiler
    /// provides, each as its type is; with `open` also one that says no type by
    /// itself and may be of the one that is asked, as `[]` of a list.
    pub(super) fn fits_provided(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &str,
        args: &[&ValueExpr],
        open: bool,
    ) -> bool {
        let is = |arg: &ValueExpr, asked: &dyn Fn(&Ty) -> bool| match self
            .alone(cx, scope, arg)
            .or_else(|| natural(arg))
        {
            Some(ty) => asked(&ty.erased()),
            None => match &arg.ungrouped().kind {
                _ if !open || self.writes_function(cx, scope, arg) => false,
                ValueExprKind::None => false,
                ValueExprKind::List(_) => asked(&Ty::List(Box::new(Ty::Int))),
                _ => true,
            },
        };
        match self.library.only_function(name) {
            Some(Ty::Function { params, .. }) => {
                params.len() == args.len()
                    && (args.iter().zip(&params)).all(|(arg, p)| is(arg, &|ty| ty == p))
            }
            _ if self.library.of_list(name) => {
                args.len() == if name == "count" { 1 } else { 2 }
                    && (args.first()).is_some_and(|arg| is(arg, &|ty| matches!(ty, Ty::List(_))))
            }
            // `constantsOf()`, `withIdentity(unidentified, identity)`.
            _ => args.len() == if name == CONSTANTS_OF { 0 } else { 2 },
        }
    }

    /// Whether `name` names several functions, told apart by the types of
    /// their parameters (SPEC.md §7.24.5).
    pub(super) fn is_overloaded(cx: &Cx<'_, 'a>, name: &str) -> bool {
        cx.overloads
            .get(name)
            .is_some_and(|keys| keys.iter().any(|k| *k != name))
    }

    /// The operator that the standard library writes once for a shape, where
    /// these operands mean it: where what its body uses is there for them, and
    /// no operator `symbol` of its own (SPEC.md §7.24.4).
    pub(super) fn shape_template(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
    ) -> Option<&'static Template> {
        let template = self.written_once(symbol, operands.len())?;
        // What a limit asks for, and what the program or the library has for
        // these operands, comes first (SPEC.md §7.20.4).
        let has = !(self.asked_for(cx, scope, true, symbol, operands, None)).is_empty()
            || !matches!(
                self.operator_for(cx, scope, symbol, operands, None),
                OperatorUse::Standard
            )
            || self.is_of_library(cx, scope, symbol, operands);
        (!has && self.body_uses(cx, scope, template, operands).is_some()).then_some(template)
    }

    /// Whether the standard library's own operator `symbol` for a built-in type is
    /// the one for these operands: `>` of two `Int`s goes with its `<`, and is not
    /// the one where `<` is an operator of the program (SPEC.md §7.24.4).
    fn is_of_library(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
    ) -> bool {
        self.built_in_type(cx, scope, symbol, operands, true)
            .is_some()
            && (self.written_once(symbol, operands.len()))
                .and_then(used_in)
                .is_none_or(|(uses, order)| {
                    let operands: Vec<&ValueExpr> = order.iter().map(|k| operands[*k]).collect();
                    matches!(
                        self.operator_for(cx, scope, uses, &operands, None),
                        OperatorUse::Standard
                    )
                })
    }

    /// The body that the standard library writes once for the operator `symbol`.
    fn written_once(&self, symbol: &str, count: usize) -> Option<&'static Template> {
        if self.standard {
            return None;
        }
        let (.., template) = self.library.of_shape(symbol, count).next()?;
        Some(template)
    }

    /// Whether the operator that the standard library writes once for a shape has
    /// a meaning for these operands, whatever the program has for them.
    pub(super) fn is_derived(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
    ) -> bool {
        self.written_once(symbol, operands.len())
            .is_some_and(|template| self.body_uses(cx, scope, template, operands).is_some())
    }

    /// The same, where the file sees that operator.
    pub(super) fn sees_template(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
    ) -> bool {
        self.written_once(symbol, operands.len())
            .and_then(|template| self.library.template_name(template))
            .is_some_and(|name| self.sees(scope.path, name))
            && self.is_derived(cx, scope, symbol, operands)
    }

    /// Whether the operator `key` of the program is for other types than what
    /// the body that the standard library writes once for `symbol` uses for these
    /// operands: with `<` for two `Card`s and for two `Pay`s, a `>` for two
    /// `Pay`s is not the one of two `Card`s, as it goes with the other `<`. The
    /// `<` that it goes with is the one that its own file means, by which it is
    /// proved ([`Self::agreement`]).
    pub(super) fn of_other_types(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        key: &'a str,
        operands: &[&ValueExpr],
    ) -> bool {
        let Some(template) = self.written_once(symbol, operands.len()) else {
            return false;
        };
        let Some(uses) = self.body_uses(cx, scope, template, operands) else {
            return false;
        };
        let Some(params) = self.params_for(cx, scope, key, operands) else {
            return false;
        };
        let names = stand_ins(params.len());
        let path = self.names().path_of(key).unwrap_or(scope.path);
        let own = parameters_scope(path, named(&names, &params));
        let operands: Vec<ValueExpr> = names.iter().map(|n| name_expr(n, nowhere())).collect();
        let operands: Vec<&ValueExpr> = operands.iter().collect();
        self.body_uses(cx, &own, template, &operands) != Some(uses)
    }

    /// The same for operands of these types of which a limit asks for `symbol`: the
    /// `<` for them is the one that a limit gets, in every file (SPEC.md §7.24.3).
    pub(super) fn is_for_others(
        &self,
        cx: &Cx<'_, 'a>,
        symbol: &str,
        key: &'a str,
        types: &[Ty],
    ) -> bool {
        let Some((template, uses, turned)) = self.turned(symbol, types) else {
            return false;
        };
        let erased = |types: Vec<Ty>| -> Vec<Ty> { types.iter().map(Ty::erased).collect() };
        let limit = match self.key_for(cx, uses, &turned, 0) {
            Some(less) => (self.params_of(cx, less, &turned)).map(|p| (less, erased(p))),
            None => {
                let plain = erased(turned);
                (self.library.operator(uses, &plain).is_some()).then_some(("", plain))
            }
        };
        let (Some(limit), Some(params)) = (limit, self.params_of(cx, key, types)) else {
            return false;
        };
        let names = stand_ins(params.len());
        let path = self.names().path_of(key).unwrap_or_default();
        let own = parameters_scope(path, named(&names, &params));
        let operands: Vec<ValueExpr> = names.iter().map(|n| name_expr(n, nowhere())).collect();
        let operands: Vec<&ValueExpr> = operands.iter().collect();
        self.body_uses(cx, &own, template, &operands) != Some(limit)
    }

    /// The types that the operator `key` takes operands of these types as.
    fn params_of(&self, cx: &Cx<'_, 'a>, key: &'a str, types: &[Ty]) -> Option<Vec<Ty>> {
        let names = stand_ins(types.len());
        let scope = parameters_scope("", named(&names, types));
        let operands: Vec<ValueExpr> = names.iter().map(|n| name_expr(n, nowhere())).collect();
        self.params_for(cx, &scope, key, &operands.iter().collect::<Vec<_>>())
    }

    /// What the library writes once for `symbol`, the operator that its body uses,
    /// and the types of that one's operands where those of `symbol` are `types`.
    fn turned(
        &self,
        symbol: &str,
        types: &[Ty],
    ) -> Option<(&'static Template, &'static str, Vec<Ty>)> {
        let template = self.written_once(symbol, types.len())?;
        let (uses, order) = used_in(template)?;
        let turned = order.iter().map(|k| types[*k].clone()).collect();
        Some((template, uses, turned))
    }

    /// The operator that the body `template` uses for these operands, and the
    /// types it is for: `<` with the operands of `>` the other way round.
    /// `None` where there is none, or one that does not give a `Bool`.
    fn body_uses(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        template: &Template,
        operands: &[&ValueExpr],
    ) -> Option<(&'a str, Vec<Ty>)> {
        let (symbol, order) = used_in(template)?;
        let operands: Vec<&ValueExpr> = order.iter().map(|k| operands[*k]).collect();
        let (key, params, result) = self.means(cx, scope, symbol, &operands)?;
        (result.erased() == Ty::Bool).then(|| (key, params.iter().map(Ty::erased).collect()))
    }

    /// The operator of the program that what the library writes once for `symbol`
    /// uses for these operands.
    pub(super) fn uses_own(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
    ) -> Option<&'a str> {
        let template = self.written_once(symbol, operands.len())?;
        let (key, _) = self.body_uses(cx, scope, template, operands)?;
        (!key.is_empty()).then_some(key)
    }

    /// What `symbol` means for these operands: the name of the operator of the
    /// program (none for one of the library or of a limit), the types it is for and
    /// what it gives.
    fn means(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        operands: &[&ValueExpr],
    ) -> Option<(&'a str, Vec<Ty>, Ty)> {
        let mut asked = self.asked_for(cx, scope, true, symbol, operands, None);
        if let Some(one) = asked.pop() {
            return (asked.is_empty()).then_some(("", one.params, one.result?));
        }
        match self.operator_for(cx, scope, symbol, operands, None) {
            OperatorUse::Own(key) => {
                let params = self.params_for(cx, scope, key, operands)?;
                Some((key, params, self.given_by(cx, scope, key, operands)?))
            }
            OperatorUse::Missing(_) => None,
            OperatorUse::Standard => {
                let of = self.built_in_type(cx, scope, symbol, operands, true)?;
                let all = vec![of; operands.len()];
                let (result, _) = self.library.operator(symbol, &all)?;
                Some(("", all, result))
            }
        }
    }

    /// A use of an operator that is written once for a shape, on operands for
    /// which its body has no meaning: `E0255`, saying what that needs (SPEC.md
    /// §7.24.4). `None` for any other use.
    pub(super) fn shape_miss(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        span: Span,
        operands: &[&ValueExpr],
    ) -> Option<Typed> {
        let template = self.written_once(symbol, operands.len())?;
        let (uses, order) = used_in(template)?;
        let turned: Vec<&ValueExpr> = order.iter().map(|k| operands[*k]).collect();
        let meant = self.operator_for(cx, scope, uses, &turned, None);
        let of_program = |o: &&ValueExpr| {
            (self.peek(cx, scope, o))
                .is_some_and(|ty| matches!(ty, Ty::ValueRef(_) | Ty::Choice(_)))
        };
        // Of built-in types only, where the program has no such `<` either, the
        // operand is what is wrong (SPEC.md §7.20.4).
        if self.is_of_library(cx, scope, symbol, operands)
            || matches!(meant, OperatorUse::Standard) && !operands.iter().any(of_program)
        {
            return None;
        }
        let before = self.out.len();
        for operand in operands {
            self.infer(cx, scope, operand, flexible(operand));
        }
        if self.out.len() > before {
            return Some(Typed::failed());
        }
        let texts: Vec<String> = (operands.iter())
            .map(|o| match self.peek(cx, scope, o) {
                Some(ty) => format!("`{}`", ty_text(&ty)),
                None => super::describe(o).to_string(),
            })
            .collect();
        let used: Vec<String> = order.iter().map(|k| texts[*k].clone()).collect();
        let why = match self.means(cx, scope, uses, &turned) {
            Some((_, _, result)) => format!("which gives `{}`, not `Bool`", ty_text(&result)),
            None => match meant {
                OperatorUse::Missing(several) if !several.is_empty() => {
                    format!("and more than one fits: {}", several.join(", "))
                }
                _ => "which the program does not have".to_string(),
            },
        };
        let text = operator_text(symbol, &texts);
        let needs = operator_text(uses, &used);
        self.report(
            Diagnostic::new(
                Code::OperatorNotDeclared,
                scope.path,
                span,
                format!("the program has no operator {text}, and would get it from {needs}, {why}"),
            )
            .with_expected(format!(
                "an operator of the program for these, or {needs} that gives a `Bool`"
            ))
            .with_found(text),
        );
        Some(Typed::failed())
    }

    /// A use of an operator on a type parameter that a shape limits: what
    /// the shape says of it (SPEC.md §7.24.3). There is nothing to run:
    /// the function is run for each list of types it is used with.
    pub(super) fn limit_operator(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        symbol: &str,
        span: Span,
        operands: &[&ValueExpr],
        quiet: bool,
    ) -> Option<Typed> {
        let place = self.asked.as_ref().map(|(_, asked)| asked.clone());
        let mut found = self.asked_for(cx, scope, true, symbol, operands, place.as_ref());
        let several = found.len() > 1;
        let some = !found.is_empty();
        let found = found.pop().filter(|_| !several);
        let limited = |ty: Ty| match ty {
            Ty::ValueRef(name) => self.shape_limits.contains_key(&name).then_some(name),
            _ => None,
        };
        let type_parameter = (operands.iter())
            .find_map(|o| limited(self.peek(cx, scope, o)?.erased()))
            .or_else(|| {
                let limited = some.then(|| self.limited_in(cx, scope, operands))?;
                Some(limited.first()?.to_string())
            })?;
        let typed: Vec<Option<Typed>> = match &found {
            Some(asked) => (operands.iter().zip(&asked.params))
                .map(|(operand, param)| Some(self.check(cx, scope, operand, param)))
                .collect(),
            None => (operands.iter())
                .map(|o| (!flexible(o)).then(|| self.infer(cx, scope, o, quiet)))
                .collect(),
        };
        if typed.iter().flatten().any(|t| t.ty.is_none()) {
            return Some(Typed::failed());
        }
        let Some(Asked { params, result }) = found else {
            let types: Vec<String> = typed
                .iter()
                .zip(operands)
                .map(|(t, o)| match t.as_ref().and_then(|t| t.ty.as_ref()) {
                    Some(ty) => format!("`{}`", ty_text(ty)),
                    None => super::describe(o).to_string(),
                })
                .collect();
            let text = operator_text(symbol, &types);
            let limit = self
                .shape_limit_name(&type_parameter)
                .unwrap_or_else(|| "its limit".to_string());
            self.report(
                Diagnostic::new(
                    Code::OperatorNotDeclared,
                    scope.path,
                    span,
                    format!(
                        "`{type_parameter}` is limited to `{limit}`, which has {} operator {text}",
                        match several {
                            true => "more than one",
                            false => "no",
                        }
                    ),
                )
                .with_expected(format!("an operator that `{limit}` asks for"))
                .with_found(text),
            );
            return Some(Typed::failed());
        };
        // What it is derived from is the limit's too.
        if let Some((_, uses, turned)) = self.turned(symbol, &params)
            && let Some((_, order)) = self.written_once(symbol, operands.len()).and_then(used_in)
        {
            self.asks_of_limit(scope, uses, operands[order[0]], turned);
        }
        self.asks_of_limit(scope, symbol, operands[0], params);
        Some(Typed {
            ty: result,
            expr: None,
        })
    }

    /// The name of the shape a type parameter is limited to.
    pub(super) fn shape_limit_name(&self, type_parameter: &str) -> Option<String> {
        self.shape_limits
            .get(type_parameter)
            .and_then(|d| d.name.as_ref())
            .map(|n| n.text.clone())
    }

    /// Whether the limit of a type parameter asks for a function `name`.
    pub(super) fn limit_asks(&self, name: &str) -> bool {
        (self.shape_limits.values())
            .any(|shape| (shape.signatures.iter()).any(|s| !s.operator && s.name.text == name))
    }

    /// The type parameters with a shape as their limit that stand in the types
    /// of these arguments, in the order in which they do.
    fn limited_in<'s>(
        &'s self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        args: &[&ValueExpr],
    ) -> Vec<&'s str> {
        if self.shape_limits.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for ty in args.iter().filter_map(|arg| self.alone(cx, scope, arg)) {
            self.limited_in_type(&ty, &mut out);
        }
        out
    }

    fn limited_in_type<'s>(&'s self, ty: &Ty, out: &mut Vec<&'s str>) {
        match ty {
            Ty::ValueRef(name) | Ty::Unidentified(name) | Ty::Identity { entity: name, .. } => {
                match self.shape_limits.get_key_value(name) {
                    Some((name, _)) if out.contains(&name.as_str()) => {}
                    Some((name, _)) => out.push(name),
                    None => {
                        for ty in self.made_parts(name).into_iter().flat_map(|(_, of)| of) {
                            self.limited_in_type(&ty, out);
                        }
                    }
                }
            }
            Ty::List(inner) | Ty::Option(inner) => self.limited_in_type(inner, out),
            Ty::Function { params, result } => {
                for ty in params.iter().chain([&**result]) {
                    self.limited_in_type(ty, out);
                }
            }
            _ => {}
        }
    }

    /// What the shapes of type parameters ask for that a use of `name` with these
    /// arguments means, in a place that asks for `asked`. The arguments are read
    /// as those of any function (SPEC.md §7.24.3), so it can be several.
    pub(super) fn asked_for(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        operator: bool,
        name: &str,
        args: &[&ValueExpr],
        asked: Option<&Ty>,
    ) -> Vec<Asked> {
        let by = |type_parameter| self.asked_by(type_parameter, operator, name, args.len());
        if !(self.shape_limits.keys()).any(|type_parameter| !by(type_parameter).is_empty()) {
            return Vec::new();
        }
        let limited = self.limited_in(cx, scope, args);
        let all = limited.into_iter().flat_map(by).collect();
        self.meant_of_limit(cx, scope, args, all, asked)
    }

    /// What a use gives that means the only one of `found`, for a peek.
    pub(super) fn asked_gives(found: Vec<Asked>) -> Option<Option<Ty>> {
        match <[Asked; 1]>::try_from(found) {
            Ok([one]) => Some(one.result),
            Err(none) if none.is_empty() => None,
            Err(_) => Some(None),
        }
    }

    /// A call of a function that a type parameter's shape asks for (SPEC.md
    /// §7.24.3); `None` when it means another one.
    pub(super) fn limit_call(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &Name,
        args: &[ValueExpr],
    ) -> Option<Typed> {
        if !self.limit_asks(&name.text) {
            return None;
        }
        let read: Vec<&ValueExpr> = args.iter().collect();
        let place = self.asked.as_ref().map(|(_, asked)| asked.clone());
        let mut found = self.asked_for(cx, scope, false, &name.text, &read, place.as_ref());
        let several = found.len() > 1;
        let Some(Asked { params, result }) = found.pop().filter(|_| !several) else {
            let asked = |type_parameter: &&&str| {
                (self.shape_limits[**type_parameter].signatures.iter())
                    .any(|s| !s.operator && s.name.text == name.text)
            };
            let limited = self.limited_in(cx, scope, &read);
            let type_parameter = limited.iter().find(asked)?.to_string();
            if !several && self.fits_one(cx, scope, &name.text, &read) {
                return None;
            }
            let before = self.out.len();
            let typed: Vec<Typed> = (args.iter())
                .map(|arg| self.infer(cx, scope, arg, flexible(arg)))
                .collect();
            if self.out.len() == before {
                let types: Vec<String> = (typed.iter().zip(args))
                    .map(|(typed, arg)| match &typed.ty {
                        Some(ty) => format!("`{}`", ty_text(ty)),
                        None => super::describe(arg).to_string(),
                    })
                    .collect();
                let found = types.join(" and ");
                let limit = (self.shape_limit_name(&type_parameter))
                    .unwrap_or_else(|| "its limit".to_string());
                self.report(
                    Diagnostic::new(
                        Code::UnknownFunction,
                        scope.path,
                        name.span,
                        format!(
                            "`{type_parameter}` is limited to `{limit}`, which has {} \
                             `{}` for {found}",
                            match several {
                                true => "more than one function",
                                false => "no function",
                            },
                            name.text
                        ),
                    )
                    .with_expected(format!("a function that `{limit}` asks for"))
                    .with_found(found),
                );
            }
            return Some(Typed::failed());
        };
        for (arg, param) in args.iter().zip(&params) {
            match param {
                Ty::Function { params, result } => {
                    self.function_argument(cx, scope, name, arg, params, result, false);
                }
                _ => {
                    self.check(cx, scope, arg, param);
                }
            }
        }
        self.asks_of_limit(scope, &name.text, args.first()?, params);
        Some(Typed {
            ty: result,
            expr: None,
        })
    }

    /// The type a call of one of several functions of a name has, without
    /// checking it.
    pub(super) fn peek_overload(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &str,
        args: &[ValueExpr],
    ) -> Option<Ty> {
        let args: Vec<&ValueExpr> = args.iter().collect();
        if let Some(result) = Self::asked_gives(self.asked_for(cx, scope, false, name, &args, None))
        {
            return result;
        }
        match self.meant(cx, scope, name, &args, None) {
            Meant::One(key) => self.given_by(cx, scope, key, &args),
            _ => None,
        }
    }

    /// The type a call of the function `key` with these arguments has, without
    /// checking it.
    pub(super) fn given_by(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        key: &str,
        args: &[&ValueExpr],
    ) -> Option<Ty> {
        let signature = cx.signatures.get(key)?;
        if signature.type_parameters.is_empty() {
            return signature.result.clone();
        }
        let bound = self.peek_type_parameters(cx, scope, signature, args);
        // Arguments that do not agree say nothing: the first type that is said
        // is one for the message only (SPEC.md §7.22.4).
        let agree = (signature.type_parameters.iter()).all(|(n, _)| bound.contains_key(n))
            && (args.iter().zip(&signature.params)).all(|(arg, param)| {
                (param.as_ref())
                    .is_none_or(|p| !self.clashes(cx, scope, arg, &self.stands_for(p, &bound)))
            });
        let result = signature.result.as_ref().filter(|_| agree)?;
        Some(self.stands_for(result, &bound))
    }

    /// The operators of the program that the standard library also writes
    /// once for a shape their types fit: each is proved to give what that
    /// one gives (SPEC.md §7.24.4).
    pub(super) fn agreements(&mut self, cx: &Cx<'_, 'a>, declared: &[(&'a str, &'a Function)]) {
        if self.standard {
            return;
        }
        for (path, function) in declared {
            let parameters = self.parameters_of(function, Vec::new());
            self.agreement_of(cx, path, function, &function.name.text, parameters);
        }
    }

    /// The same of one operator, or of its use `name`, with these parameters.
    pub(super) fn agreement_of(
        &mut self,
        cx: &Cx<'_, 'a>,
        path: &str,
        function: &Function,
        name: &str,
        parameters: Parameters<'_>,
    ) {
        let Some(operator) = &function.operator else {
            return;
        };
        if function.has_broken_members || parameters.params.iter().any(|(_, ty)| ty.is_none()) {
            return;
        }
        let names: Vec<&str> = (function.params.iter())
            .map(|p| p.name.text.as_str())
            .collect();
        let requires: Vec<&ValueExpr> = function.requires.iter().map(|(_, e)| e).collect();
        let used = (operator.text.as_str(), operator.span);
        self.agreement(cx, path, name, used, &names, parameters, &requires);
    }

    /// The rule that the operator `name`, `symbol` on `names`, which are among its
    /// `parameters`, gives what the one that the standard library writes once
    /// for a shape does: for all values of its parameters for which its
    /// `requires` hold, as `(a > b) = (b < a)`. Nothing when no such operator is
    /// written, or its body has no meaning for these types.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn agreement(
        &mut self,
        cx: &Cx<'_, 'a>,
        path: &str,
        name: &str,
        (symbol, span): (&str, Span),
        names: &[&str],
        parameters: Parameters<'_>,
        requires: &[&ValueExpr],
    ) {
        let Some((shape, _, template)) = self.library.of_shape(symbol, names.len()).next() else {
            return;
        };
        let shape = shape.to_string();
        let scope = Scope {
            functions: parameters.functions,
            ..parameters_scope(path, parameters.params)
        };
        let operands: Vec<ValueExpr> = names.iter().map(|n| name_expr(n, span)).collect();
        let own = operator_expr(symbol, operands.clone(), span);
        let refs: Vec<&ValueExpr> = operands.iter().collect();
        if self.body_uses(cx, &scope, template, &refs).is_none() {
            return;
        }
        let written = template.apply(&refs, span, span);
        let group = |e: ValueExpr| ValueExpr {
            kind: ValueExprKind::Group(Box::new(e)),
            span,
        };
        let mut rule = operator_expr("=", vec![group(own), group(written)], span);
        let requires = requires
            .iter()
            .map(|e| group((*e).clone()))
            .reduce(|a, b| operator_expr("and", vec![a, b], span));
        if let Some(requires) = requires {
            rule = operator_expr("implies", vec![requires, group(rule)], span);
        }
        self.sites.clear();
        self.refine_sites.clear();
        let before = self.out.len();
        let typed = self.check(cx, &scope, &rule, &Ty::Bool);
        if let (Some(expr), true) = (typed.expr, self.out.len() == before) {
            self.sites.push(span);
            self.agreements.push(crate::run::Agreement {
                path: path.to_string(),
                name: name.to_string(),
                shape,
                names: parameters.names,
                params: scope.params.into_iter().filter_map(|(_, ty)| ty).collect(),
                expr,
                site: self.sites.len() - 1,
                sites: std::mem::take(&mut self.sites),
                refine_sites: std::mem::take(&mut self.refine_sites),
            });
        }
        self.sites.clear();
        self.refine_sites.clear();
    }
}

impl Checker<'_> {
    /// Whether a value of the type `found` has the fields of the shape.
    pub(super) fn has_fields_of(&self, found: &Ty, shape: &str) -> bool {
        self.fits_as_held(found, &Ty::ValueRef(shape.to_string()))
    }

    /// What the fields of a value lack to fit the shape `to`, a line for each
    /// (SPEC.md §7.18.3): each has to be there, and to become what the shape asks
    /// for in the way that `fits` says.
    pub(super) fn field_misses(
        &self,
        from: &[Field],
        to: &[Field],
        fits: impl Fn(&Ty, &Ty) -> bool,
    ) -> Vec<String> {
        let mut problems = Vec::new();
        for field in to {
            let Some(own) = from.iter().find(|f| f.name.text == field.name.text) else {
                problems.push(format!(
                    "it has no field `{}: {}`",
                    field.name.text,
                    crate::generics::type_text(&field.ty)
                ));
                continue;
            };
            if let (Some(have), Some(want)) = (self.resolve(&own.ty), self.resolve(&field.ty))
                && !fits(&have, &want)
            {
                problems.push(format!(
                    "its field `{}` is `{}`, not `{}`",
                    field.name.text,
                    ty_text(&have),
                    ty_text(&want)
                ));
            }
        }
        problems
    }

    /// Whether an argument of the type `found` is of the type `param`, without
    /// becoming another: refinements count as their base, and a shape is fit by
    /// what has its fields (SPEC.md §7.18.3).
    pub(super) fn is_as_asked(&self, param: &Ty, found: &Ty) -> bool {
        match (param, found) {
            (Ty::ValueRef(name), _) if self.is_fit_by_fields(name) => {
                self.has_fields_of(found, name)
            }
            (Ty::List(param), Ty::List(found)) | (Ty::Option(param), Ty::Option(found)) => {
                self.is_as_asked(param, found)
            }
            _ => param.erased() == found.erased(),
        }
    }

    /// For each operator the standard library declares for its own types
    /// and also writes once for a shape those types fit, the rule that
    /// the two give the same (SPEC.md §7.24.4): `>` on `Int` is `b < a`.
    pub(crate) fn standard_agreements(&mut self) {
        let signatures = HashMap::new();
        let overloads = HashMap::new();
        let requires = Default::default();
        let broken = Default::default();
        let cx = Cx {
            signatures: &signatures,
            overloads: &overloads,
            requires: &requires,
            broken: &broken,
        };
        let library = self.library;
        for declaration in &library.declarations {
            let crate::standard::Kind::Operator { symbol, params, .. } = &declaration.kind else {
                continue;
            };
            let names: Vec<&str> = ["a", "b"].into_iter().take(params.len()).collect();
            let types = params.iter().cloned().map(Some);
            let parameters = Parameters {
                params: names.iter().copied().zip(types).collect(),
                names: names.iter().map(|n| n.to_string()).collect(),
                functions: Vec::new(),
            };
            self.agreement(
                &cx,
                declaration.path,
                &declaration.name,
                (symbol, nowhere()),
                &names,
                parameters,
                &[],
            );
        }
    }
}

/// Whether a literal that is `alone` on its own can be read as `param`
/// (SPEC.md §7.17.5).
pub(super) fn literal_as(alone: &Ty, param: &Ty) -> bool {
    matches!(
        (alone, param.plain()),
        (Ty::Int, Ty::Decimal) | (Ty::String, Ty::Date | Ty::Instant)
    )
}

/// The functions of the program by the name a call uses, and its operators by
/// their symbol: one name for several, each in a file named after it and its
/// parameter types (SPEC.md §7.24.5).
pub(super) fn overloads<'a>(
    declared: &[(&'a str, &'a Function)],
) -> HashMap<&'a str, Vec<&'a str>> {
    let mut out: HashMap<&'a str, Vec<&'a str>> = HashMap::new();
    // A constant is no function that a call names (SPEC.md §7.42.3).
    let functions = declared.iter().filter(|(_, f)| !is_constant(f));
    for (_, function) in functions {
        let name = function.name.text.as_str();
        let used = match &function.operator {
            Some(operator) => operator.text.as_str(),
            None => called_name(name),
        };
        out.entry(used).or_default().push(name);
    }
    out
}
