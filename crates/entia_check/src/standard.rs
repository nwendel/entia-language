//! The standard library (SPEC.md §7.21): the files of `standard/`, built
//! into the compiler. They say which types and operators exist: the
//! checker reads its types and operators from them. What the compiler
//! provides is what an `intrinsic` declaration can ask for; an operator
//! with a body means its body. [`problems`] reports every file the
//! compiler cannot follow, and a test fails when there is one.

use crate::core::Ty;
use crate::file_stem;
use crate::generics::type_text;
use crate::run::{ArithOp, OrderOp};
use entia_diagnostics::Span;
use entia_syntax::ast::{
    Decl, DeclKind, OperationKind, SourceFile, TypeRef, ValueExpr, ValueExprKind,
    function_file_name, operator_name,
};
use std::sync::OnceLock;

macro_rules! file {
    ($name:literal) => {
        (
            concat!("standard/", $name),
            include_str!(concat!("../../../standard/", $name)),
        )
    };
}

/// Every file of the standard library, in path order: its path and its
/// text.
pub const FILES: [(&str, &str); 106] = [
    file!("Addable.shape.entia"),
    file!("Bool.value.entia"),
    file!("Decimal.value.entia"),
    file!("Decimal.zero.constant.entia"),
    file!("Int.value.entia"),
    file!("Int.zero.constant.entia"),
    file!("Option.type.entia"),
    file!("Ordered.shape.entia"),
    file!("Primitive.value.entia"),
    file!("String.value.entia"),
    file!("Type.shape.entia"),
    file!("Value.shape.entia"),
    file!("and.operator.Bool.Bool.entia"),
    file!("atLeast.operator.Decimal.Decimal.entia"),
    file!("atLeast.operator.Int.Int.entia"),
    file!("atLeast.operator.Item.Item.entia"),
    file!("atMost.operator.Decimal.Decimal.entia"),
    file!("atMost.operator.Int.Int.entia"),
    file!("atMost.operator.Item.Item.entia"),
    file!("collections/Counted.value.entia"),
    file!("collections/List.type.entia"),
    file!("collections/all.function.List.function.entia"),
    file!("collections/allPaired.function.List.List.function.entia"),
    file!("collections/any.function.List.function.entia"),
    file!("collections/areUnique.function.List.function.entia"),
    file!("collections/append.function.List.Item.entia"),
    file!("collections/at.function.List.Int.entia"),
    file!("collections/contains.function.List.Item.entia"),
    file!("collections/count.function.List.entia"),
    file!("collections/count.function.List.function.entia"),
    file!("collections/countBy.function.List.function.entia"),
    file!("collections/first.function.List.function.entia"),
    file!("collections/firstOrNone.function.List.function.entia"),
    file!("collections/max.function.List.entia"),
    file!("collections/maxOrNone.function.List.entia"),
    file!("collections/min.function.List.entia"),
    file!("collections/minOrNone.function.List.entia"),
    file!("collections/orderBy.function.List.function.entia"),
    file!("collections/select.function.List.function.entia"),
    file!("collections/sum.function.List.function.entia"),
    file!("collections/take.function.List.Int.entia"),
    file!("collections/where.function.List.function.entia"),
    file!("console/Console.ask.operation.entia"),
    file!("console/Console.effect.entia"),
    file!("console/Console.write.operation.entia"),
    file!("constantsOf.function.entia"),
    file!("entities/Aggregate.shape.entia"),
    file!("entities/Entity.shape.entia"),
    file!("entities/Identity.type.entia"),
    file!("entities/Deleted.type.entia"),
    file!("entities/Unidentified.type.entia"),
    file!("entities/withIdentity.function.Unidentified.Identity.entia"),
    file!("equal.operator.Item.Item.entia"),
    file!("failures/AlreadyStored.value.entia"),
    file!("failures/BrokenInvariant.value.entia"),
    file!("failures/BrokenRule.value.entia"),
    file!("failures/Done.value.entia"),
    file!("failures/EndOfInput.value.entia"),
    file!("failures/NotFound.value.entia"),
    file!("greaterThan.operator.Decimal.Decimal.entia"),
    file!("greaterThan.operator.Int.Int.entia"),
    file!("greaterThan.operator.Item.Item.entia"),
    file!("implies.operator.Bool.Bool.entia"),
    file!("lessThan.operator.Decimal.Decimal.entia"),
    file!("lessThan.operator.Int.Int.entia"),
    file!("lessThan.operator.String.String.entia"),
    file!("minus.operator.Decimal.Decimal.entia"),
    file!("minus.operator.Int.Int.entia"),
    file!("negate.operator.Decimal.entia"),
    file!("negate.operator.Int.entia"),
    file!("not.operator.Bool.entia"),
    file!("notEqual.operator.Item.Item.entia"),
    file!("or.operator.Bool.Bool.entia"),
    file!("plus.operator.Decimal.Decimal.entia"),
    file!("plus.operator.Int.Int.entia"),
    file!("remainder.function.Int.Int.entia"),
    file!("storage/FileDb.all.operation.entia"),
    file!("storage/FileDb.delete.operation.entia"),
    file!("storage/FileDb.effect.entia"),
    file!("storage/FileDb.exists.operation.entia"),
    file!("storage/FileDb.get.operation.entia"),
    file!("storage/FileDb.insert.operation.Unidentified.entia"),
    file!("storage/FileDb.insert.operation.entia"),
    file!("storage/FileDb.save.operation.entia"),
    file!("storage/MemoryDb.all.operation.entia"),
    file!("storage/MemoryDb.delete.operation.entia"),
    file!("storage/MemoryDb.effect.entia"),
    file!("storage/MemoryDb.exists.operation.entia"),
    file!("storage/MemoryDb.get.operation.entia"),
    file!("storage/MemoryDb.insert.operation.Unidentified.entia"),
    file!("storage/MemoryDb.insert.operation.entia"),
    file!("storage/MemoryDb.save.operation.entia"),
    file!("text/StructuredString.value.entia"),
    file!("text/StructuredStringPlaceholder.value.entia"),
    file!("text/StructuredStringTemplate.value.entia"),
    file!("text/TrimmedNotEmptyString.value.entia"),
    file!("text/isInt.function.String.entia"),
    file!("text/length.function.String.entia"),
    file!("text/toInt.function.String.entia"),
    file!("text/trim.function.String.entia"),
    file!("time/Date.value.entia"),
    file!("time/Instant.value.entia"),
    file!("time/lessThan.operator.Date.Date.entia"),
    file!("time/lessThan.operator.Instant.Instant.entia"),
    file!("times.operator.Decimal.Decimal.entia"),
    file!("times.operator.Int.Int.entia"),
];

/// The types the compiler can provide for an `intrinsic value`
/// (SPEC.md §5.1). A type exists when a file of `standard/` declares it.
const TYPES: [(&str, Ty); 6] = [
    ("Bool", Ty::Bool),
    ("Int", Ty::Int),
    ("Decimal", Ty::Decimal),
    ("String", Ty::String),
    ("Date", Ty::Date),
    ("Instant", Ty::Instant),
];

/// The shapes the compiler gives a meaning (SPEC.md §7.21.6): what a type
/// parameter can be limited to without a shape that asks for something.
pub const KINDS: [&str; 4] = ["Type", "Value", "Entity", "Aggregate"];

/// A declaration of the standard library.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Declaration {
    pub path: &'static str,
    /// The declared name: that of the file, without `.entia`.
    pub name: String,
    pub kind: Kind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Kind {
    Type(Ty),
    /// A type that takes one type: `List`, `Option`.
    TypeOf(Of),
    Operator {
        symbol: String,
        params: Vec<Ty>,
        result: Ty,
        meaning: Meaning,
    },
    /// `=` or `/=`: for every value type.
    OperatorOfValues {
        symbol: String,
        meaning: Meaning,
    },
    Function {
        params: Vec<Ty>,
        result: Ty,
    },
    /// `withIdentity`: an `Unidentified<Item>` and an `Identity<Item>` give the
    /// `Item` (SPEC.md §7.34.7).
    Identify,
    /// `count`, `at` or `append`: what the compiler provides for every
    /// `List<Item>` (SPEC.md §7.40).
    OfList,
    /// `constantsOf<Item: Type>(): List<Item>`: the constants of the type
    /// the place gives (SPEC.md §7.42.9).
    ConstantsOf,
    /// A function written in Entia: `function where<Item: Type>(...) { ... }`.
    /// A program has it as if one of its own files declared it
    /// ([`program_files`], SPEC.md §7.41).
    Written,
    /// A value written in Entia: `value TrimmedNotEmptyString refines
    /// String { ... }`. A program has it as if one of its own files
    /// declared it ([`program_files`], SPEC.md §7.21.5).
    Value,
    /// `intrinsic shape Type { }`: one of the kinds `Type`, `Value`,
    /// `Entity` and `Aggregate`; the compiler says which declarations fit
    /// (SPEC.md §7.21.6).
    KindShape,
    /// `shape Ordered<Item: Type> { operator "<"(a: Item, b: Item): Bool }`: what a
    /// type must have to fit (SPEC.md §7.24).
    Shape(Box<Decl>),
    /// `operator ">"<Item: Ordered>(a: Item, b: Item): Bool { ... }`: for
    /// all operands that its body has a meaning for and that have no `>` of
    /// their own (SPEC.md §7.24.4).
    OperatorOfShape {
        symbol: String,
        shape: String,
        result: Ty,
        template: Template,
    },
    /// `intrinsic effect Console { supports { console } }` (SPEC.md
    /// §7.26.1): the deployable kinds that support it.
    Effect {
        supports: Vec<String>,
        /// Whether it has a `commit { }` block (SPEC.md §7.32.2).
        commit: bool,
    },
    /// `intrinsic operation Console.ask(question: String): String { }`: an
    /// operation of `effect`, named `Effect.name`.
    Operation {
        effect: String,
        params: Vec<Ty>,
        /// The type of the value it gives, when it gives one (SPEC.md
        /// §7.26.4, §7.27.1).
        result: Option<Ty>,
        /// What it does (SPEC.md §7.32.1).
        kind: OperationKind,
        /// The values it can fail with (SPEC.md §7.60.3).
        fails: Vec<String>,
    },
    /// `intrinsic operation FileDb.get(id: Identity<Aggregate>): Aggregate
    /// { }`: an operation of a store, for any aggregate (SPEC.md §7.28.1).
    StoreOperation {
        effect: String,
        op: StoreOp,
        /// What it does (SPEC.md §7.32.1).
        kind: OperationKind,
        /// The values it can fail with (SPEC.md §7.60.3).
        fails: Vec<String>,
    },
}

/// The operations of a store (SPEC.md §7.28.3).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize)]
#[serde(rename_all = "camelCase")]
pub enum StoreOp {
    Insert,
    /// What the store has with the identity of the aggregate given becomes
    /// that aggregate.
    Save,
    Get,
    Exists,
    All,
    /// `insert` of an `Unidentified<...>`: the store gives the identity
    /// and gives the aggregate back (SPEC.md §7.34.3).
    Assign,
    /// `delete(order.purge())`: the aggregate a deletion gave is taken out
    /// of the store (SPEC.md §7.28.3).
    Delete,
}

/// What follows the name of a store's operation in the name the library
/// keeps it under, and in its file's name, when a second operation shares
/// the name (SPEC.md §7.34.3).
const ASSIGN_SUFFIX: &str = ".Unidentified";

/// The effects that are stores (SPEC.md §7.28.1).
pub const STORES: [&str; 2] = ["FileDb", "MemoryDb"];

/// The failures of the operations the compiler provides (SPEC.md §7.60.3).
pub const NOT_FOUND: &str = "NotFound";
pub const ALREADY_STORED: &str = "AlreadyStored";
pub const BROKEN_INVARIANT: &str = "BrokenInvariant";
pub const BROKEN_RULE: &str = "BrokenRule";
pub const END_OF_INPUT: &str = "EndOfInput";
/// What `try` gives for a call that ended well and gives no value.
pub const DONE: &str = "Done";

/// Each operation of a store: its name, what it does, what it can fail
/// with, and its header as the file writes it after the name.
const STORE_OPERATIONS: [(&str, StoreOp, OperationKind, &[&str], &str); 7] = [
    (
        "insert",
        StoreOp::Assign,
        OperationKind::Atomic,
        &[],
        "(unidentified: Unidentified<Aggregate>): Aggregate",
    ),
    (
        "insert",
        StoreOp::Insert,
        OperationKind::Atomic,
        &[ALREADY_STORED],
        "(stored: Aggregate)",
    ),
    (
        "save",
        StoreOp::Save,
        OperationKind::Atomic,
        &[NOT_FOUND],
        "(changed: Aggregate)",
    ),
    (
        "get",
        StoreOp::Get,
        OperationKind::Read,
        &[NOT_FOUND, BROKEN_INVARIANT],
        "(id: Identity<Aggregate>): Aggregate",
    ),
    (
        "exists",
        StoreOp::Exists,
        OperationKind::Read,
        &[],
        "(id: Identity<Aggregate>): Bool",
    ),
    (
        "all",
        StoreOp::All,
        OperationKind::Read,
        &[BROKEN_INVARIANT],
        "(): List<Aggregate>",
    ),
    (
        "delete",
        StoreOp::Delete,
        OperationKind::Atomic,
        &[NOT_FOUND],
        "(deleted: Deleted<Aggregate>)",
    ),
];

/// The types that take one type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Of {
    List,
    Option,
    /// `Identity<Order>`: the id of an aggregate (SPEC.md §7.28.2).
    Identity,
    /// `Unidentified<Order>`: an aggregate without its identity (SPEC.md
    /// §7.34).
    Unidentified,
    /// `Deleted<Order>`: what a deletion gives, which a store's `delete`
    /// takes (SPEC.md §7.28.3).
    Deleted,
}

impl Of {
    /// The limit of its type parameter, as the standard library writes it.
    fn limit(self) -> &'static str {
        match self {
            Of::List | Of::Option => "Type",
            Of::Identity => "Entity",
            Of::Unidentified | Of::Deleted => "Aggregate",
        }
    }
}

/// What a use of an operator of the standard library means.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Meaning {
    /// `intrinsic`: what the compiler provides.
    Intrinsic(Intrinsic),
    /// Written in Entia: a use is its body, with the operands in place of
    /// the parameters (SPEC.md §7.21.4).
    Body(Template),
}

/// What the compiler provides for an `intrinsic operator`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Intrinsic {
    Arith {
        op: ArithOp,
        dec: bool,
    },
    Neg {
        dec: bool,
    },
    Order {
        op: OrderOp,
        dec: bool,
    },
    /// `<` on two texts, dates or instants.
    TextBefore,
    Not,
    And,
    Or,
    Implies,
    Equal,
}

/// The body of an operator written in Entia: one `return` of an
/// expression that names each parameter once.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Template {
    pub params: Vec<String>,
    pub expr: ValueExpr,
}

impl Template {
    /// The body with `operands` in place of the parameters; the rest of it
    /// is placed at `span`, the use, so that what is reported about it is
    /// reported where the operator is used: `span` the whole use,
    /// `op_span` its operator.
    pub fn apply(&self, operands: &[&ValueExpr], span: Span, op_span: Span) -> ValueExpr {
        let at = (span, op_span);
        fn go(e: &ValueExpr, t: &Template, operands: &[&ValueExpr], at: (Span, Span)) -> ValueExpr {
            let (span, op_span) = at;
            let sub = |e: &ValueExpr| Box::new(go(e, t, operands, at));
            let kind = match &e.kind {
                ValueExprKind::Name(name) => {
                    if let Some(i) = t.params.iter().position(|p| p == name) {
                        return operands[i].clone();
                    }
                    e.kind.clone()
                }
                ValueExprKind::Unary { op, of, .. } => ValueExprKind::Unary {
                    op: *op,
                    op_span,
                    of: sub(of),
                },
                ValueExprKind::Binary {
                    op, left, right, ..
                } => ValueExprKind::Binary {
                    op: *op,
                    op_span,
                    left: sub(left),
                    right: sub(right),
                },
                ValueExprKind::Group(of) => ValueExprKind::Group(sub(of)),
                other => other.clone(),
            };
            ValueExpr { kind, span }
        }
        go(&self.expr, self, operands, at)
    }
}

/// The standard library as the compiler read it: what exists, and what
/// each operator means.
#[derive(Debug, Default)]
pub struct Library {
    pub declarations: Vec<Declaration>,
    /// Where a file cannot be read, or asks for what the compiler does not
    /// provide; empty in a build that passed its tests. Such a file
    /// declares nothing.
    pub problems: Vec<String>,
}

impl Library {
    /// The declaration with this name, if the standard library has one.
    pub fn get(&self, name: &str) -> Option<&Declaration> {
        self.declarations.iter().find(|d| d.name == name)
    }

    /// The types the standard library declares, with the number of types
    /// each takes.
    pub fn types(&self) -> impl Iterator<Item = (&str, usize)> {
        self.declarations.iter().filter_map(|d| match d.kind {
            Kind::Type(_) => Some((d.name.as_str(), 0)),
            Kind::TypeOf(_) => Some((d.name.as_str(), 1)),
            _ => None,
        })
    }

    /// Whether the standard library declares an effect of this name
    /// (SPEC.md §7.26.1).
    pub fn is_effect(&self, name: &str) -> bool {
        self.get(name)
            .is_some_and(|d| matches!(d.kind, Kind::Effect { .. }))
    }

    /// The effects the standard library declares.
    pub fn effects(&self) -> impl Iterator<Item = &str> {
        self.declarations
            .iter()
            .filter(|d| matches!(d.kind, Kind::Effect { .. }))
            .map(|d| d.name.as_str())
    }

    /// The operation `name` of `effect`: its parameters, and the type of
    /// the value it gives, when it gives one.
    pub fn operation(&self, effect: &str, name: &str) -> Option<(&[Ty], Option<&Ty>)> {
        match &self.get(&format!("{effect}.{name}"))?.kind {
            Kind::Operation {
                effect: of,
                params,
                result,
                ..
            } if of == effect => Some((params.as_slice(), result.as_ref())),
            _ => None,
        }
    }

    /// The operation `name` of the store `effect` (SPEC.md §7.28.1).
    pub fn store_operation(&self, effect: &str, name: &str) -> Option<StoreOp> {
        match &self.get(&format!("{effect}.{name}"))?.kind {
            Kind::StoreOperation { effect: of, op, .. } if of == effect => Some(*op),
            _ => None,
        }
    }

    /// The type of the identities the store `effect` gives, when it has an
    /// `insert` that takes an `Unidentified<...>` (SPEC.md §7.34.3). That it
    /// is `Int` is known here of the stores there are: the header of the
    /// operation cannot say it yet (PLAN.md, "To review with Niklas").
    pub(crate) fn store_gives(&self, effect: &str) -> Option<Ty> {
        self.get(&format!("{effect}.insert{ASSIGN_SUFFIX}"))
            .is_some_and(|d| matches!(d.kind, Kind::StoreOperation { .. }))
            .then_some(Ty::Int)
    }

    /// Whether the operation `name` of `effect` gives a value (SPEC.md
    /// §7.26.4, §7.28.3).
    pub fn operation_gives_value(&self, effect: &str, name: &str) -> bool {
        match self.get(&format!("{effect}.{name}")).map(|d| &d.kind) {
            Some(Kind::Operation {
                effect: of, result, ..
            }) => of == effect && result.is_some(),
            Some(Kind::StoreOperation { effect: of, op, .. }) => {
                of == effect && !matches!(op, StoreOp::Insert | StoreOp::Save | StoreOp::Delete)
            }
            _ => false,
        }
    }

    /// What the operation `name` of `effect` does: the word in front of
    /// `operation` in its file (SPEC.md §7.32.1).
    pub fn operation_kind(&self, effect: &str, name: &str) -> Option<OperationKind> {
        match &self.get(&format!("{effect}.{name}"))?.kind {
            Kind::Operation {
                effect: of, kind, ..
            }
            | Kind::StoreOperation {
                effect: of, kind, ..
            } if of == effect => Some(*kind),
            _ => None,
        }
    }

    /// The values the operation `name` of `effect` can fail with (SPEC.md
    /// §7.60.3).
    pub fn operation_fails(&self, effect: &str, name: &str) -> &[String] {
        match self.get(&format!("{effect}.{name}")).map(|d| &d.kind) {
            Some(Kind::Operation { fails, .. } | Kind::StoreOperation { fails, .. }) => fails,
            _ => &[],
        }
    }

    /// The values the operation `op` of the store `effect` can fail with
    /// (SPEC.md §7.60.3).
    pub fn store_fails(&self, effect: &str, op: StoreOp) -> &[String] {
        (self.declarations.iter())
            .find_map(|d| match &d.kind {
                Kind::StoreOperation {
                    effect: of,
                    op: does,
                    fails,
                    ..
                } if of == effect && *does == op => Some(&fails[..]),
                _ => None,
            })
            .unwrap_or(&[])
    }

    /// Whether the effect has a `commit { }` block, which runs when a
    /// command that uses it ends well (SPEC.md §7.32.2).
    pub fn commits(&self, effect: &str) -> bool {
        self.get(effect)
            .is_some_and(|d| matches!(d.kind, Kind::Effect { commit: true, .. }))
    }

    /// Whether the effect is a store (SPEC.md §7.28.1).
    pub fn is_store(&self, effect: &str) -> bool {
        STORES.contains(&effect) && self.is_effect(effect)
    }

    /// The names of the operations of `effect`.
    pub fn operations<'s>(&'s self, effect: &'s str) -> impl Iterator<Item = &'s str> {
        self.declarations.iter().filter_map(move |d| match &d.kind {
            Kind::Operation { effect: of, .. } | Kind::StoreOperation { effect: of, .. }
                if of == effect =>
            {
                let name = d.name.strip_prefix(effect)?.strip_prefix('.')?;
                // The second `insert` has the name of the first.
                (!name.ends_with(ASSIGN_SUFFIX)).then_some(name)
            }
            _ => None,
        })
    }

    /// Whether the standard library declares `withIdentity` (SPEC.md §7.34.7).
    pub fn identifies(&self) -> bool {
        self.get(IDENTIFY)
            .is_some_and(|d| matches!(d.kind, Kind::Identify))
    }

    /// Whether the standard library declares `constantsOf` (SPEC.md
    /// §7.42.9).
    pub fn constants_of(&self) -> bool {
        self.get(CONSTANTS_OF)
            .is_some_and(|d| matches!(d.kind, Kind::ConstantsOf))
    }

    /// Whether the standard library declares this function of lists
    /// (SPEC.md §7.40): `count`, `at` or `append`.
    pub fn of_list(&self, name: &str) -> bool {
        self.get(name)
            .is_some_and(|d| matches!(d.kind, Kind::OfList))
    }

    /// The function `name` of the standard library whose file is named
    /// `stem`: the one for those parameter types (SPEC.md §7.24.5).
    pub fn function_for(&self, name: &str, stem: &str) -> Option<&Declaration> {
        self.declarations.iter().find(|d| {
            d.name == name
                && matches!(
                    d.kind,
                    Kind::Function { .. }
                        | Kind::OfList
                        | Kind::Written
                        | Kind::Identify
                        | Kind::ConstantsOf
                )
                && d.path
                    .rsplit('/')
                    .next()
                    .and_then(|f| f.strip_suffix(".entia"))
                    == Some(stem)
        })
    }

    /// The name of the file, without `.entia`, of the function `name`
    /// that the compiler provides (SPEC.md §1.5.3).
    pub fn provided_stem(&self, name: &str) -> Option<&str> {
        self.declarations
            .iter()
            .find(|d| {
                d.name == name
                    && matches!(
                        d.kind,
                        Kind::Function { .. } | Kind::OfList | Kind::Identify | Kind::ConstantsOf
                    )
            })
            .and_then(|d| d.path.rsplit('/').next())
            .and_then(|f| f.strip_suffix(".entia"))
    }

    /// Whether the standard library declares a function of this name.
    pub fn is_function(&self, name: &str) -> bool {
        self.get(name)
            .is_some_and(|d| matches!(d.kind, Kind::Function { .. }))
    }

    /// The type of the function of this name that the standard library
    /// provides, if there is one only.
    pub fn only_function(&self, name: &str) -> Option<Ty> {
        let mut found = (self.declarations.iter()).filter_map(|d| match &d.kind {
            Kind::Function { params, result } if d.name == name => Some(Ty::Function {
                params: params.clone(),
                result: Box::new(result.clone()),
            }),
            _ => None,
        });
        found.next().filter(|_| found.next().is_none())
    }

    /// The shape of this name, if the standard library declares one.
    pub fn shape(&self, name: &str) -> Option<&Decl> {
        self.get(name).and_then(|d| match &d.kind {
            Kind::Shape(decl) => Some(decl.as_ref()),
            _ => None,
        })
    }

    /// The operators `symbol` for `count` operands that are written once for
    /// a shape: the shape, the result and the body (SPEC.md §7.24.4).
    pub fn of_shape(
        &self,
        symbol: &str,
        count: usize,
    ) -> impl Iterator<Item = (&str, &Ty, &Template)> {
        self.declarations.iter().filter_map(move |d| match &d.kind {
            Kind::OperatorOfShape {
                symbol: s,
                shape,
                result,
                template,
            } if s == symbol && template.params.len() == count => {
                Some((shape.as_str(), result, template))
            }
            _ => None,
        })
    }

    /// Whether the standard library declares a type of this name.
    pub fn is_type(&self, name: &str) -> bool {
        self.types().any(|(n, _)| n == name)
    }

    /// The type parameter of the type `name` and its limit, when it takes a
    /// type (SPEC.md §7.22.1).
    pub fn limit_of_type(&self, name: &str) -> Option<(&'static str, &'static str)> {
        match &self.get(name)?.kind {
            Kind::TypeOf(of) => Some(("Item", of.limit())),
            _ => None,
        }
    }

    /// The type a name stands for, with its type argument when it takes
    /// one; `None` when the standard library has no such type or the
    /// number of arguments is not its.
    pub fn ty(&self, name: &str, arg: Option<Ty>) -> Option<Ty> {
        match (&self.get(name)?.kind, arg) {
            (Kind::Type(ty), None) => Some(ty.clone()),
            (Kind::TypeOf(Of::List), Some(arg)) => Some(Ty::List(Box::new(arg))),
            (Kind::TypeOf(Of::Option), Some(arg)) => Some(Ty::Option(Box::new(arg))),
            _ => None,
        }
    }

    /// The operator `symbol` for operands of these types, with its result.
    /// `=` and `/=` are for two operands of one type; whether that type
    /// can be compared is the checker's to say.
    pub fn operator(&self, symbol: &str, operands: &[Ty]) -> Option<(Ty, &Meaning)> {
        self.declarations.iter().find_map(|d| match &d.kind {
            Kind::Operator {
                symbol: s,
                params,
                result,
                meaning,
            } if s == symbol && params == operands => Some((result.clone(), meaning)),
            Kind::OperatorOfValues { symbol: s, meaning }
                if s == symbol && matches!(operands, [a, b] if a == b) =>
            {
                Some((Ty::Bool, meaning))
            }
            _ => None,
        })
    }

    /// The name of the declaration of the operator `symbol` for operands
    /// of these types: `plus.operator.Int.Int` (SPEC.md §1.5.3).
    pub fn operator_name(&self, symbol: &str, operands: &[Ty]) -> Option<&str> {
        self.declarations
            .iter()
            .find(|d| match &d.kind {
                Kind::Operator {
                    symbol: s, params, ..
                } => s == symbol && params == operands,
                Kind::OperatorOfValues { symbol: s, .. } => {
                    s == symbol && matches!(operands, [a, b] if a == b)
                }
                _ => false,
            })
            .map(|d| d.name.as_str())
    }

    /// The name of the declaration whose body `template` is.
    pub fn template_name(&self, template: &Template) -> Option<&str> {
        self.declarations
            .iter()
            .find(|d| match &d.kind {
                Kind::Operator {
                    meaning: Meaning::Body(t),
                    ..
                }
                | Kind::OperatorOfValues {
                    meaning: Meaning::Body(t),
                    ..
                } => std::ptr::eq(t, template),
                Kind::OperatorOfShape { template: t, .. } => std::ptr::eq(t, template),
                _ => false,
            })
            .map(|d| d.name.as_str())
    }

    /// What the compiler provides for `symbol` on operands of these types.
    pub fn intrinsic(&self, symbol: &str, operands: &[Ty]) -> Option<Intrinsic> {
        match self.operator(symbol, operands)? {
            (_, Meaning::Intrinsic(intrinsic)) => Some(*intrinsic),
            _ => None,
        }
    }

    /// The operators `symbol` for `count` operands that are written in
    /// Entia: those for every value, and those for these types.
    pub fn bodies(
        &self,
        symbol: &str,
        count: usize,
    ) -> impl Iterator<Item = (Option<&[Ty]>, &Template)> {
        self.declarations.iter().filter_map(move |d| match &d.kind {
            Kind::Operator {
                symbol: s,
                params,
                meaning: Meaning::Body(t),
                ..
            } if s == symbol && params.len() == count => Some((Some(params.as_slice()), t)),
            Kind::OperatorOfValues {
                symbol: s,
                meaning: Meaning::Body(t),
            } if s == symbol && count == 2 => Some((None, t)),
            _ => None,
        })
    }

    /// The types whose operands `symbol` takes when every operand has the
    /// same type, in the order of the files: `Int` and `Decimal` for `+`.
    pub fn operand_types(&self, symbol: &str, count: usize) -> Vec<&Ty> {
        self.declarations
            .iter()
            .filter_map(|d| match &d.kind {
                Kind::Operator {
                    symbol: s, params, ..
                } if s == symbol
                    && params.len() == count
                    && params.iter().all(|p| *p == params[0]) =>
                {
                    Some(&params[0])
                }
                _ => None,
            })
            .collect()
    }
}

/// What the compiler provides for each `intrinsic operator` (SPEC.md
/// §7.17.3, §7.17.5), by the name of its file (§7.20.2), with its
/// parameter and result types.
fn provided_operators() -> Vec<(String, &'static str, Vec<Ty>, Ty, Intrinsic)> {
    let mut out = Vec::new();
    for (name, ty, dec) in [("Int", Ty::Int, false), ("Decimal", Ty::Decimal, true)] {
        for (symbol, op) in [
            ("+", ArithOp::Add),
            ("-", ArithOp::Sub),
            ("*", ArithOp::Mul),
        ] {
            out.push((
                operator_name(symbol, &[name, name]),
                symbol,
                vec![ty.clone(), ty.clone()],
                ty.clone(),
                Intrinsic::Arith { op, dec },
            ));
        }
        out.push((
            operator_name("-", &[name]),
            "-",
            vec![ty.clone()],
            ty.clone(),
            Intrinsic::Neg { dec },
        ));
        for (symbol, op) in [
            ("<", OrderOp::Lt),
            ("<=", OrderOp::Le),
            (">", OrderOp::Gt),
            (">=", OrderOp::Ge),
        ] {
            out.push((
                operator_name(symbol, &[name, name]),
                symbol,
                vec![ty.clone(), ty.clone()],
                Ty::Bool,
                Intrinsic::Order { op, dec },
            ));
        }
    }
    for (name, ty) in [
        ("String", Ty::String),
        ("Date", Ty::Date),
        ("Instant", Ty::Instant),
    ] {
        out.push((
            operator_name("<", &[name, name]),
            "<",
            vec![ty.clone(), ty],
            Ty::Bool,
            Intrinsic::TextBefore,
        ));
    }
    out.push((
        operator_name("not", &["Bool"]),
        "not",
        vec![Ty::Bool],
        Ty::Bool,
        Intrinsic::Not,
    ));
    for (word, intrinsic) in [
        ("and", Intrinsic::And),
        ("or", Intrinsic::Or),
        ("implies", Intrinsic::Implies),
    ] {
        out.push((
            operator_name(word, &["Bool", "Bool"]),
            word,
            vec![Ty::Bool, Ty::Bool],
            Ty::Bool,
            intrinsic,
        ));
    }
    out
}

/// The function that gives an `Unidentified<...>` its identity (SPEC.md
/// §7.34.7).
pub const IDENTIFY: &str = "withIdentity";

/// The function that gives every constant of a type (SPEC.md §7.42.9).
pub const CONSTANTS_OF: &str = "constantsOf";

/// The functions the compiler provides for an `intrinsic function`
/// (SPEC.md §7.23.7), with their parameter and result types.
fn provided_functions() -> Vec<(String, Vec<Ty>, Ty)> {
    vec![
        ("length".to_string(), vec![Ty::String], Ty::Int),
        ("trim".to_string(), vec![Ty::String], Ty::String),
        // With `requires { positiveDivisor: b > 0 }` (SPEC.md §7.26.7).
        ("remainder".to_string(), vec![Ty::Int, Ty::Int], Ty::Int),
        // Whether a text says a whole number, and the number, with
        // `requires { isNumber: isInt(text) }` (SPEC.md §7.27.2).
        ("isInt".to_string(), vec![Ty::String], Ty::Bool),
        ("toInt".to_string(), vec![Ty::String], Ty::Int),
    ]
}

/// The functions of lists the compiler provides (SPEC.md §7.40): each for
/// every `List<Item>`.
pub const OF_LIST: [&str; 3] = ["count", "at", "append"];

/// The rule of `at` (SPEC.md §7.40.2): its name, and that the position is
/// from 0 to the count of the list less one.
pub const IN_RANGE: &str = "inRange";

/// What `list[identity]` is and its rule: the list has an entity with that
/// identity (SPEC.md §7.14.3).
pub const FOUND: (&str, &str) = ("list[identity]", "isThere");

/// Whether a function of lists is declared as the compiler provides it.
fn provided_of_list(function: &entia_syntax::ast::Function) -> bool {
    let plain = |ty: &TypeRef, name: &str| ty.args.is_none() && ty.name.text == name;
    let list = |ty: &TypeRef| {
        ty.name.text == "List" && matches!(ty.args.as_deref(), Some([arg]) if plain(arg, "Item"))
    };
    let stand_in = matches!(
        function.type_parameters.as_slice(),
        [s] if s.name.text == "Item" && s.limit.text == "Type"
    );
    let params: Vec<&TypeRef> = function.params.iter().map(|p| &p.ty).collect();
    let rules: Vec<&str> = function
        .requires
        .iter()
        .map(|(name, _)| name.text.as_str())
        .collect();
    stand_in
        && function.body.is_empty()
        && match function.name.text.as_str() {
            "count" => {
                matches!(params.as_slice(), [a] if list(a))
                    && plain(&function.result, "Int")
                    && rules.is_empty()
            }
            // `inRange: position >= 0 and position < count(items)`.
            "at" => {
                matches!(params.as_slice(), [a, b] if list(a) && plain(b, "Int"))
                    && plain(&function.result, "Item")
                    && rules == [IN_RANGE]
            }
            _ => {
                matches!(params.as_slice(), [a, b] if list(a) && plain(b, "Item"))
                    && list(&function.result)
                    && rules.is_empty()
            }
        }
}

/// The rule of `remainder` (SPEC.md §7.26.7): its name, and that its
/// divisor, the second parameter, is above zero.
pub const POSITIVE_DIVISOR: &str = "positiveDivisor";

/// The rule of `toInt` (SPEC.md §7.27.2): its name, and that `isInt` is
/// true of its text.
pub const IS_NUMBER: &str = "isNumber";

/// Whether the `requires` of an intrinsic function is the one the
/// compiler provides with it: none, for `toInt` the rule `isNumber` that
/// calls `isInt` with its parameter, or for `remainder` `positiveDivisor: b
/// > 0` over its second parameter.
fn provided_requires(function: &entia_syntax::ast::Function) -> bool {
    use entia_syntax::ast::BinaryOp;
    if function.name.text == "toInt" {
        let [(name, rule)] = function.requires.as_slice() else {
            return false;
        };
        let Some(text) = function.params.first() else {
            return false;
        };
        let ValueExprKind::Call {
            name: callee, args, ..
        } = &rule.kind
        else {
            return false;
        };
        return name.text == IS_NUMBER
            && callee.text == "isInt"
            && matches!(args.as_slice(), [arg] if matches!(&arg.kind, ValueExprKind::Name(n) if *n == text.name.text));
    }
    if function.name.text != "remainder" {
        return function.requires.is_empty();
    }
    let [(name, rule)] = function.requires.as_slice() else {
        return false;
    };
    let Some(divisor) = function.params.get(1) else {
        return false;
    };
    let ValueExprKind::Binary {
        op: BinaryOp::Greater,
        left,
        right,
        ..
    } = &rule.kind
    else {
        return false;
    };
    name.text == POSITIVE_DIVISOR
        && matches!(&left.kind, ValueExprKind::Name(n) if *n == divisor.name.text)
        && matches!(&right.kind, ValueExprKind::Integer(digits) if digits == "0")
}

/// The effects the compiler provides (SPEC.md §7.26.5), each with its
/// operations: the name, the parameters, and the type of the value it
/// gives, when it gives one.
type ProvidedEffect = (
    &'static str,
    Vec<(
        &'static str,
        OperationKind,
        Vec<Ty>,
        Option<Ty>,
        &'static [&'static str],
    )>,
);

fn provided_effects() -> Vec<ProvidedEffect> {
    vec![
        (
            "Console",
            vec![
                (
                    "write",
                    OperationKind::Immediate,
                    vec![Ty::String],
                    None,
                    &[],
                ),
                // The line as the text it is (SPEC.md §7.27.1); the question
                // is written at once.
                (
                    "ask",
                    OperationKind::Immediate,
                    vec![Ty::String],
                    Some(Ty::String),
                    &[END_OF_INPUT],
                ),
            ],
        ),
        // The stores: their operations are `STORE_OPERATIONS` (SPEC.md
        // §7.28.1).
        ("FileDb", Vec::new()),
        ("MemoryDb", Vec::new()),
    ]
}

/// An operation without its word (SPEC.md §7.32.1).
const KIND_MISSING: &str =
    "an operation says what it does: `read`, `immediate` or `atomic` in front of `operation`";

/// The word of an intrinsic operation is not what the compiler's
/// operation does: its body would do more than its word says (SPEC.md
/// §7.32.1).
fn kind_differs(does: OperationKind, written: OperationKind) -> String {
    format!(
        "the operation is `{}`, and what the compiler provides for it is `{}`",
        written.word(),
        does.word()
    )
}

fn failures(operation: &entia_syntax::ast::OperationDecl) -> Vec<String> {
    operation.fails.iter().map(|n| n.text.clone()).collect()
}

/// The `fails` block of an intrinsic operation is not what the compiler's
/// operation can fail with (SPEC.md §7.60.3).
fn fails_differ(can: &[&str]) -> String {
    match can {
        [] => "the compiler's operation cannot fail: it has no `fails` block".to_string(),
        can => format!(
            "the compiler's operation has `fails {{ {} }}`",
            can.join(", ")
        ),
    }
}

/// A type of the header of a declaration in `standard/`: one of the
/// types the compiler provides, declared in a file of the folder too.
fn scalar(ty: &TypeRef, declared: &[&str]) -> Option<Ty> {
    if ty.args.is_some() || !declared.contains(&ty.name.text.as_str()) {
        return None;
    }
    TYPES
        .iter()
        .find(|(name, _)| *name == ty.name.text)
        .map(|(_, ty)| ty.clone())
}

/// The standard library built into the compiler, read once.
/// The files of the standard library that a program has as its own:
/// the values written in Entia (SPEC.md §7.21.5), each with the path it
/// has in the program, `.entia/libraries/standard/<file>`.
pub fn program_files() -> impl Iterator<Item = (String, &'static str)> {
    let library = load();
    FILES
        .iter()
        .filter(|(path, _)| {
            library
                .declarations
                .iter()
                .any(|d| d.path == *path && matches!(d.kind, Kind::Value | Kind::Written))
        })
        .map(|(path, text)| (format!(".entia/libraries/{path}"), *text))
}

pub fn load() -> &'static Library {
    static LIBRARY: OnceLock<Library> = OnceLock::new();
    LIBRARY.get_or_init(|| read(&FILES))
}

/// `operator "="<Item: Value>(a: Item, b: Item): Bool`: the header of an
/// operator for every value type, and its type parameter.
fn of_values(function: &entia_syntax::ast::Function) -> Option<&str> {
    let [type_parameter] = function.type_parameters.as_slice() else {
        return None;
    };
    let [a, b] = function.params.as_slice() else {
        return None;
    };
    let is = |ty: &TypeRef, name: &str| ty.args.is_none() && ty.name.text == name;
    (type_parameter.limit.text == "Value"
        && is(&a.ty, &type_parameter.name.text)
        && is(&b.ty, &type_parameter.name.text)
        && is(&function.result, "Bool"))
    .then_some(type_parameter.name.text.as_str())
}

/// `operator ">"<Item: Ordered>(a: Item, b: Item): Bool`: the header of
/// an operator for every type that fits a shape of the standard library,
/// each parameter of that type; the shape.
fn of_shape<'f>(function: &'f entia_syntax::ast::Function, shapes: &[&str]) -> Option<&'f str> {
    let [type_parameter] = function.type_parameters.as_slice() else {
        return None;
    };
    let limit = type_parameter.limit.text.as_str();
    let all = function
        .params
        .iter()
        .all(|p| p.ty.args.is_none() && p.ty.name.text == type_parameter.name.text);
    (shapes.contains(&limit) && all && !function.params.is_empty()).then_some(limit)
}

/// The body of an operator written in Entia, as a use applies it: one
/// `return` whose expression names each parameter once, and nothing else
/// by name (SPEC.md §7.21.4).
fn template(function: &entia_syntax::ast::Function) -> Result<Template, &'static str> {
    use entia_syntax::ast::Statement;
    let [Statement::Return(expr)] = function.body.as_slice() else {
        return Err("the body of an operator is one `return` of an expression");
    };
    let params: Vec<String> = function
        .params
        .iter()
        .map(|p| p.name.text.clone())
        .collect();
    fn names<'e>(e: &'e ValueExpr, out: &mut Vec<&'e str>) -> bool {
        match &e.kind {
            ValueExprKind::Name(name) => {
                out.push(name);
                true
            }
            ValueExprKind::Unary { of, .. } | ValueExprKind::Group(of) => names(of, out),
            ValueExprKind::Binary { left, right, .. } => names(left, out) && names(right, out),
            ValueExprKind::Integer(_)
            | ValueExprKind::Decimal(_)
            | ValueExprKind::String(_)
            | ValueExprKind::Bool(_) => true,
            _ => false,
        }
    }
    let mut used = Vec::new();
    if !names(expr, &mut used) {
        return Err("the body of an operator uses only operators, literals and its parameters");
    }
    let once = params
        .iter()
        .all(|p| used.iter().filter(|u| **u == p).count() == 1);
    if !once || used.len() != params.len() {
        return Err("the body of an operator names each parameter once");
    }
    Ok(Template {
        params,
        expr: expr.clone(),
    })
}

/// The standard library in `files`: what each file declares, and every
/// file that cannot be read or asks for what the compiler does not
/// provide. Bodies are checked by [`problems`].
pub fn read(files: &[(&'static str, &'static str)]) -> Library {
    let mut library = Library::default();
    let provided = provided_operators();
    let parsed: Vec<(&'static str, &'static str, Option<SourceFile>)> = files
        .iter()
        .map(|(path, text)| {
            let parsed = entia_syntax::parse_source(path, text.as_bytes());
            if let Some(first) = parsed.diagnostics.first() {
                library
                    .problems
                    .push(format!("{path}: {} {}", first.code, first.message));
                return (*path, *text, None);
            }
            if parsed.formatted().as_deref() != Some(*text) {
                library
                    .problems
                    .push(format!("{path}: not in the canonical layout"));
            }
            (*path, *text, Some(parsed.lower()))
        })
        .collect();
    // The types first: an operator's header names them.
    let declared_types: Vec<&str> = parsed
        .iter()
        .filter_map(|(_, _, file)| {
            let decl = file.as_ref()?.decl.as_ref()?;
            (decl.intrinsic.is_some() && decl.kind == DeclKind::Value)
                .then(|| decl.name.as_ref().map(|n| n.text.as_str()))?
        })
        .collect();
    let declared_shapes: Vec<&str> = parsed
        .iter()
        .filter_map(|(_, _, file)| {
            let decl = file.as_ref()?.decl.as_ref()?;
            (decl.kind == DeclKind::Shape).then(|| decl.name.as_ref().map(|n| n.text.as_str()))?
        })
        .collect();
    for (path, _, file) in &parsed {
        let path = *path;
        let Some(file) = file else { continue };
        let stem = file_stem(path);
        let mut problem = |what: &str| library.problems.push(format!("{path}: {what}"));
        let mut declare = |name: String, kind: Kind| {
            library.declarations.push(Declaration { path, name, kind });
        };
        if let Some(effect) = &file.effect {
            let known = provided_effects()
                .into_iter()
                .any(|(name, _)| name == effect.name.text);
            if effect.intrinsic.is_none() || effect.has_broken_members {
                problem(
                    "an effect of the standard library is `intrinsic` with its `supports` block",
                );
            } else if format!("{}.effect", effect.name.text) != stem {
                problem("the file is not named after its declaration");
            } else if !known {
                problem("the compiler provides no such effect");
            } else {
                declare(
                    effect.name.text.clone(),
                    Kind::Effect {
                        supports: effect.supports.iter().map(|n| n.text.clone()).collect(),
                        commit: effect.commit.is_some(),
                    },
                );
            }
            continue;
        }
        if let Some(operation) = &file.operation
            && STORES.contains(&operation.effect.text.as_str())
        {
            // An operation of a store, for any aggregate (SPEC.md §7.28.1).
            let effect = &operation.effect.text;
            let params: Vec<String> = operation
                .params
                .iter()
                .map(|p| format!("{}: {}", p.name.text, type_text(&p.ty)))
                .collect();
            let header = match &operation.result {
                None => format!("({})", params.join(", ")),
                Some(result) => format!("({}): {}", params.join(", "), type_text(result)),
            };
            // Two operations of one name differ in what they take; the
            // second names it in its file (SPEC.md §7.34.3).
            let known = STORE_OPERATIONS
                .iter()
                .find(|(name, .., written)| *name == operation.name.text && *written == header)
                .or_else(|| {
                    STORE_OPERATIONS
                        .iter()
                        .find(|(name, ..)| *name == operation.name.text)
                });
            let suffix = match known {
                Some((_, StoreOp::Assign, ..)) => ASSIGN_SUFFIX,
                _ => "",
            };
            if format!("{effect}.{}.operation{suffix}", operation.name.text) != stem {
                problem("the file is not named after its declaration");
            } else {
                match (known, operation.kind) {
                    (_, None) => problem(KIND_MISSING),
                    (Some((_, op, does, can, written)), Some((kind, _)))
                        if *written == header && operation.type_parameters.is_empty() =>
                    {
                        if kind != *does {
                            problem(&kind_differs(*does, kind));
                        }
                        let fails = failures(operation);
                        if fails != *can {
                            problem(&fails_differ(can));
                        }
                        declare(
                            format!("{effect}.{}{suffix}", operation.name.text),
                            Kind::StoreOperation {
                                effect: effect.clone(),
                                op: *op,
                                kind,
                                fails,
                            },
                        );
                    }
                    _ => problem("the compiler provides no such operation"),
                }
            }
            continue;
        }
        if let Some(operation) = &file.operation {
            let effect = &operation.effect.text;
            let declared = parsed.iter().any(|(_, _, f)| {
                f.as_ref()
                    .and_then(|f| f.effect.as_ref())
                    .is_some_and(|e| e.name.text == *effect)
            });
            let params: Option<Vec<Ty>> = operation
                .params
                .iter()
                .map(|p| scalar(&p.ty, &declared_types))
                .collect();
            // An operation has no type parameters (SPEC.md §7.27.1).
            let result = match (&operation.result, operation.type_parameters.as_slice()) {
                (None, []) => Some(None),
                (Some(result), []) => scalar(result, &declared_types).map(Some),
                _ => None,
            };
            let known = provided_effects()
                .into_iter()
                .filter(|(name, _)| name == effect)
                .flat_map(|(_, operations)| operations)
                .find(|(name, ..)| *name == operation.name.text);
            if format!("{effect}.{}.operation", operation.name.text) != stem {
                problem("the file is not named after its declaration");
            } else if !declared {
                problem(&format!(
                    "E0201 the effect `{effect}` of this operation is not declared in the folder"
                ));
            } else {
                match (known, params, result, operation.kind) {
                    (_, _, _, None) => problem(KIND_MISSING),
                    (
                        Some((_, does, of, gives, can)),
                        Some(params),
                        Some(result),
                        Some((kind, _)),
                    ) if of == params && gives == result => {
                        if kind != does {
                            problem(&kind_differs(does, kind));
                        }
                        let fails = failures(operation);
                        if fails != can {
                            problem(&fails_differ(can));
                        }
                        declare(
                            format!("{effect}.{}", operation.name.text),
                            Kind::Operation {
                                effect: effect.clone(),
                                params,
                                result,
                                kind,
                                fails,
                            },
                        );
                    }
                    _ => problem("the compiler provides no such operation"),
                }
            }
            continue;
        }
        if let Some(of) = &file.intrinsic_type {
            let which = match of.name.text.as_str() {
                "List" => Some(Of::List),
                "Option" => Some(Of::Option),
                "Identity" => Some(Of::Identity),
                "Unidentified" => Some(Of::Unidentified),
                "Deleted" => Some(Of::Deleted),
                _ => None,
            };
            let limit = which.map_or("Type", Of::limit);
            let one = matches!(of.type_parameters.as_slice(), [s] if s.limit.text == limit);
            match which {
                None => problem("the compiler provides no such type"),
                Some(_) if format!("{}.type", of.name.text) != stem => {
                    problem("the file is not named after its declaration")
                }
                Some(_) if !one => {
                    problem("the compiler provides this type for one type, of any kind")
                }
                Some(which) => declare(of.name.text.clone(), Kind::TypeOf(which)),
            }
        } else if let Some((function, operator, item)) = file.function.as_ref().and_then(|f| {
            let operator = f.operator.as_ref()?;
            matches!(operator.text.as_str(), "=" | "/=")
                .then(|| Some((f, operator, of_values(f)?)))?
        }) {
            let name = operator_name(&operator.text, &[item, item]);
            if name != stem {
                problem("the file is not named after its declaration");
            } else if !function.requires.is_empty() || function.has_broken_members {
                problem("the declaration is not as the compiler has it");
            } else if function.intrinsic.is_some() {
                if operator.text == "=" {
                    let meaning = Meaning::Intrinsic(Intrinsic::Equal);
                    declare(
                        name,
                        Kind::OperatorOfValues {
                            symbol: operator.text.clone(),
                            meaning,
                        },
                    );
                } else {
                    problem("the compiler provides no such operator; write it with `=`");
                }
            } else {
                match template(function) {
                    Ok(t) => declare(
                        name,
                        Kind::OperatorOfValues {
                            symbol: operator.text.clone(),
                            meaning: Meaning::Body(t),
                        },
                    ),
                    Err(why) => problem(why),
                }
            }
        } else if let Some(decl) = file.decl.as_ref().filter(|d| d.kind == DeclKind::Shape) {
            let name = decl.name.as_ref().map(|n| n.text.as_str()).unwrap_or("");
            if format!("{name}.shape") != stem {
                problem("the file is not named after its declaration");
            } else if decl.intrinsic.is_some() {
                if !KINDS.contains(&name) {
                    problem("the compiler provides no such shape");
                } else if decl.has_broken_members
                    || !decl.fields.is_empty()
                    || !decl.signatures.is_empty()
                    || !decl.constants.is_empty()
                    || !decl.type_parameters.is_empty()
                {
                    problem(
                        "an intrinsic shape has no type parameters and nothing between its braces",
                    );
                } else {
                    declare(name.to_string(), Kind::KindShape);
                }
            } else if decl.has_broken_members {
                problem("a shape of the standard library is written as in a program");
            } else {
                declare(name.to_string(), Kind::Shape(Box::new(decl.clone())));
            }
        } else if let Some((function, operator, shape)) = file.function.as_ref().and_then(|f| {
            let operator = f.operator.as_ref()?;
            Some((f, operator, of_shape(f, &declared_shapes)?))
        }) {
            let result = scalar(&function.result, &declared_types);
            if function.name.text != stem {
                problem("the file is not named after its declaration");
            } else if function.intrinsic.is_some()
                || !function.requires.is_empty()
                || function.has_broken_members
            {
                problem("an operator for the types of a shape has a body and no `requires`");
            } else if let Some(result) = result {
                match template(function) {
                    Ok(template) => declare(
                        function.name.text.clone(),
                        Kind::OperatorOfShape {
                            symbol: operator.text.clone(),
                            shape: shape.to_string(),
                            result,
                            template,
                        },
                    ),
                    Err(why) => problem(why),
                }
            } else {
                problem("a declaration of the standard library is for the types it declares");
            }
        } else if let Some(decl) = &file.decl {
            let name = decl.name.as_ref().map(|n| n.text.as_str()).unwrap_or("");
            if decl.intrinsic.is_none() && decl.kind == DeclKind::Value {
                if format!("{name}.value") != stem {
                    problem("the file is not named after its declaration");
                } else if decl.has_broken_members {
                    problem("a value of the standard library is written as in a program");
                } else {
                    declare(name.to_string(), Kind::Value);
                }
            } else if decl.intrinsic.is_none() || decl.kind != DeclKind::Value {
                problem("only values, `intrinsic type` and operators are read so far");
            } else if format!("{name}.value") != stem {
                problem("the file is not named after its declaration");
            } else if !decl.fields.is_empty()
                || !decl.invariants.is_empty()
                || decl.has_broken_members
            {
                problem("an intrinsic value has nothing between its braces");
            } else if let Some((_, ty)) = TYPES.iter().find(|(known, _)| *known == name) {
                declare(name.to_string(), Kind::Type(ty.clone()));
            } else {
                problem("the compiler provides no such type");
            }
        } else if let Some(constant) = &file.constant {
            // A constant, written in Entia (SPEC.md §7.42.7): the program
            // checks it, as one of its own.
            if format!("{}.constant", constant.full_name()) != stem {
                problem("the file is not named after its declaration");
            } else {
                declare(constant.full_name(), Kind::Written);
            }
        } else if let Some(function) = &file.function
            && function.operator.is_none()
            && function.name.text == CONSTANTS_OF
        {
            // `constantsOf<Item: Type>(): List<Item>` (SPEC.md §7.42.9): its
            // type parameter comes from the place the list goes, as the
            // type of `FileDb.all()` does.
            let fits = matches!(
                function.type_parameters.as_slice(),
                [s] if s.name.text == "Item" && s.limit.text == "Type"
            ) && function.params.is_empty()
                && function.result.name.text == "List"
                && matches!(function.result.args.as_deref(), Some([arg])
                    if arg.args.is_none() && arg.name.text == "Item");
            if function.intrinsic.is_none() {
                problem("only intrinsic functions are read so far");
            } else if function_file_name(&function.name.text, &function.params) != stem {
                problem("the file is not named after its declaration");
            } else if !function.requires.is_empty()
                || !function.body.is_empty()
                || function.has_broken_members
            {
                problem("an intrinsic function has nothing between its braces");
            } else if !fits {
                problem("the compiler provides no function with these types");
            } else {
                declare(function.name.text.clone(), Kind::ConstantsOf);
            }
        } else if let Some(function) = &file.function
            && function.operator.is_none()
            && function.name.text == IDENTIFY
        {
            // `withIdentity<Item: Aggregate>(unidentified: Unidentified<Item>,
            // identity: Identity<Item>): Item` (SPEC.md §7.34.7): for every
            // aggregate.
            let of = |ty: &TypeRef, wrapper: &str| {
                ty.name.text == wrapper
                    && matches!(ty.args.as_deref(), Some([arg]) if arg.args.is_none() && arg.name.text == "Item")
            };
            let stand_in = matches!(
                function.type_parameters.as_slice(),
                [s] if s.name.text == "Item" && s.limit.text == "Aggregate"
            );
            let fits = stand_in
                && matches!(function.params.as_slice(), [a, b]
                    if of(&a.ty, "Unidentified") && of(&b.ty, "Identity"))
                && function.result.args.is_none()
                && function.result.name.text == "Item";
            if function.intrinsic.is_none() {
                problem("only intrinsic functions are read so far");
            } else if function_file_name(&function.name.text, &function.params) != stem {
                problem("the file is not named after its declaration");
            } else if !function.requires.is_empty()
                || !function.body.is_empty()
                || function.has_broken_members
            {
                problem("an intrinsic function has nothing between its braces");
            } else if !fits {
                problem("the compiler provides no function with these types");
            } else {
                declare(function.name.text.clone(), Kind::Identify);
            }
        } else if let Some(function) = &file.function
            && function.operator.is_none()
            && function.intrinsic.is_none()
        {
            // A function written in Entia (SPEC.md §7.41): the program
            // checks it, as one of its own.
            if function_file_name(&function.name.text, &function.params) != stem {
                problem("the file is not named after its declaration");
            } else if function.has_broken_members || function.body.is_empty() {
                problem("a function written in Entia has a body");
            } else {
                declare(function.name.text.clone(), Kind::Written);
            }
        } else if let Some(function) = &file.function
            && function.operator.is_none()
            && OF_LIST.contains(&function.name.text.as_str())
        {
            if function.intrinsic.is_none() {
                problem("only intrinsic functions are read so far");
            } else if function_file_name(&function.name.text, &function.params) != stem {
                problem("the file is not named after its declaration");
            } else if function.has_broken_members || !provided_of_list(function) {
                problem("the compiler provides no function with these types and rules");
            } else {
                declare(function.name.text.clone(), Kind::OfList);
            }
        } else if let Some(function) = &file.function {
            let params: Option<Vec<Ty>> = function
                .params
                .iter()
                .map(|p| scalar(&p.ty, &declared_types))
                .collect();
            let result = scalar(&function.result, &declared_types);
            let (Some(params), Some(result)) = (params, result) else {
                problem("a declaration of the standard library is for the types it declares");
                continue;
            };
            let Some(operator) = &function.operator else {
                let known = provided_functions().into_iter().find(|(name, of, gives)| {
                    *name == function.name.text && params == *of && result == *gives
                });
                if function.intrinsic.is_none() {
                    problem("only intrinsic functions are read so far");
                } else if function_file_name(&function.name.text, &function.params) != stem {
                    problem("the file is not named after its declaration");
                } else if !provided_requires(function) || function.has_broken_members {
                    problem(
                        "an intrinsic function has nothing between its braces but the \
                         `requires` the compiler provides with it",
                    );
                } else if known.is_none() {
                    problem("the compiler provides no function with these types");
                } else {
                    declare(
                        function.name.text.clone(),
                        Kind::Function { params, result },
                    );
                }
                continue;
            };
            if function.name.text != stem {
                problem("the file is not named after its declaration");
            } else if !function.requires.is_empty() || function.has_broken_members {
                problem("an operator of the standard library has no `requires` yet");
            } else if function.intrinsic.is_some() {
                let known = provided
                    .iter()
                    .find(|(name, ..)| *name == function.name.text);
                match known {
                    Some((_, symbol, of, gives, intrinsic))
                        if operator.text == *symbol && params == *of && result == *gives =>
                    {
                        declare(
                            function.name.text.clone(),
                            Kind::Operator {
                                symbol: operator.text.clone(),
                                params,
                                result,
                                meaning: Meaning::Intrinsic(*intrinsic),
                            },
                        );
                    }
                    _ => problem("the compiler provides no operator with these types"),
                }
            } else {
                match template(function) {
                    Ok(t) => declare(
                        function.name.text.clone(),
                        Kind::Operator {
                            symbol: operator.text.clone(),
                            params,
                            result,
                            meaning: Meaning::Body(t),
                        },
                    ),
                    Err(why) => problem(why),
                }
            }
        } else {
            problem("no declaration");
        }
    }
    // An effect with `atomic` operations has a `commit` block, and one
    // without them has none (SPEC.md §7.32.2).
    let mut wrong = Vec::new();
    for d in &library.declarations {
        let Kind::Effect { commit, .. } = d.kind else {
            continue;
        };
        let atomic = library.declarations.iter().any(|o| {
            matches!(&o.kind,
                Kind::Operation { effect, kind: OperationKind::Atomic, .. }
                | Kind::StoreOperation { effect, kind: OperationKind::Atomic, .. }
                    if *effect == d.name)
        });
        match (atomic, commit) {
            (true, false) => wrong.push(format!(
                "{}: an effect with `atomic` operations has a `commit {{ }}` block",
                d.path
            )),
            (false, true) => wrong.push(format!(
                "{}: an effect without `atomic` operations has no `commit` block",
                d.path
            )),
            _ => {}
        }
    }
    library.problems.extend(wrong);
    library
}

/// Every problem of the standard library built into the compiler: the
/// files that cannot be read, the bodies that do not check, and what the
/// compiler provides that no file declares. A test keeps this empty.
pub fn problems() -> Vec<String> {
    let library = load();
    let mut problems = library.problems.clone();
    let sources: Vec<(&str, SourceFile)> = FILES
        .iter()
        .filter_map(|(path, text)| {
            let parsed = entia_syntax::parse_source(path, text.as_bytes());
            parsed
                .diagnostics
                .is_empty()
                .then(|| (*path, parsed.lower()))
        })
        .collect();
    // The declarations with a body are checked as a program is.
    let with_body: Vec<crate::File<'_>> = sources
        .iter()
        .filter(|(_, syntax)| {
            syntax
                .function
                .as_ref()
                .is_some_and(|f| f.intrinsic.is_none())
                || syntax.decl.as_ref().is_some_and(|d| {
                    matches!(d.kind, DeclKind::Shape | DeclKind::Value) && d.intrinsic.is_none()
                })
        })
        .map(|(path, syntax)| crate::File { path, syntax })
        .collect();
    let (diagnostics, _) = crate::check_standard(&with_body, library);
    for diagnostic in diagnostics {
        problems.push(format!(
            "{}: {} {}",
            diagnostic.file, diagnostic.code, diagnostic.message
        ));
    }
    let missing = TYPES
        .iter()
        .map(|(name, _)| name.to_string())
        .chain([
            "List".to_string(),
            "Option".to_string(),
            "Identity".to_string(),
            "Unidentified".to_string(),
            "Deleted".to_string(),
        ])
        .chain(STORES.iter().flat_map(|store| {
            STORE_OPERATIONS.iter().map(move |(name, op, ..)| match op {
                StoreOp::Assign => format!("{store}.{name}{ASSIGN_SUFFIX}"),
                _ => format!("{store}.{name}"),
            })
        }))
        .chain(provided_operators().into_iter().map(|(name, ..)| name))
        .chain(provided_functions().into_iter().map(|(name, ..)| name))
        .chain([IDENTIFY.to_string(), CONSTANTS_OF.to_string()])
        .chain(KINDS.iter().map(|name| name.to_string()))
        .chain(OF_LIST.iter().map(|name| name.to_string()))
        .chain(
            provided_effects()
                .into_iter()
                .flat_map(|(effect, operations)| {
                    std::iter::once(effect.to_string()).chain(
                        operations
                            .into_iter()
                            .map(move |(name, ..)| format!("{effect}.{name}")),
                    )
                }),
        )
        .chain([operator_name("=", &["Item", "Item"])])
        .filter(|name| library.get(name).is_none());
    for name in missing {
        problems.push(format!(
            "standard/{name}.entia: the compiler provides `{name}`, and no file declares it"
        ));
    }
    problems
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_files_and_the_compiler_agree() {
        let problems = problems();
        assert!(problems.is_empty(), "{problems:#?}");
        assert_eq!(load().declarations.len(), FILES.len());
    }

    /// The standard library with these files changed (`Some`) or left
    /// out (`None`).
    fn library(changes: &[(&str, Option<&'static str>)]) -> &'static Library {
        let files: Vec<(&'static str, &'static str)> = FILES
            .iter()
            .filter_map(
                |(path, text)| match changes.iter().find(|(p, _)| p == path) {
                    Some((_, changed)) => changed.map(|text| (*path, text)),
                    None => Some((*path, *text)),
                },
            )
            .collect();
        Box::leak(Box::new(read(&files)))
    }

    /// The diagnostic codes and typed functions of a program of one file.
    fn program(
        library: &'static Library,
        path: &str,
        text: &str,
    ) -> (Vec<&'static str>, Vec<crate::run::Function>) {
        let syntax = entia_syntax::parse_source(path, text.as_bytes()).lower();
        let files = [crate::File {
            path,
            syntax: &syntax,
        }];
        let (diagnostics, functions) = crate::check_functions_with(&files, library);
        (diagnostics.iter().map(|d| d.code).collect(), functions)
    }

    const TWICE: &str = "function twice(a: Int): Int {\n    return a * 2\n}\n";
    const DIFFER: &str = "function differ(a: String, b: String): Bool {\n    return a /= b\n}\n";

    #[test]
    fn an_operator_exists_when_its_file_does() {
        let (codes, _) = program(load(), "twice.function.Int.entia", TWICE);
        assert!(codes.is_empty(), "{codes:?}");
        let without = library(&[("standard/times.operator.Int.Int.entia", None)]);
        let (codes, _) = program(without, "twice.function.Int.entia", TWICE);
        assert_eq!(codes, ["E0226"]);
    }

    #[test]
    fn a_type_exists_when_its_file_does() {
        let without = library(&[("standard/time/Date.value.entia", None)]);
        assert!(without.get("Date").is_none());
        let (codes, _) = program(
            without,
            "later.function.Date.entia",
            "function later(a: Date): Date {\n    return a\n}\n",
        );
        assert_eq!(codes, ["E0201", "E0201"]);
    }

    #[test]
    fn a_use_of_an_operator_written_in_entia_is_its_body() {
        use crate::run::{Expr, FnStmt};
        let equal = Expr::Equal {
            ty: Ty::String,
            left: Box::new(Expr::Param(0)),
            right: Box::new(Expr::Param(1)),
        };
        let (codes, functions) = program(load(), "differ.function.String.String.entia", DIFFER);
        assert!(codes.is_empty(), "{codes:?}");
        assert_eq!(
            functions[0].body,
            [FnStmt::Return(Expr::Not(Box::new(equal.clone())))]
        );
        // Another body gives another meaning.
        let changed = library(&[(
            "standard/notEqual.operator.Item.Item.entia",
            Some(
                "/// Whether the two differ.\noperator \"/=\"<Item: Value>(a: Item, b: Item): \
                 Bool {\n    return a = b\n}\n",
            ),
        )]);
        assert!(changed.problems.is_empty(), "{:#?}", changed.problems);
        let (codes, functions) = program(changed, "differ.function.String.String.entia", DIFFER);
        assert!(codes.is_empty(), "{codes:?}");
        assert_eq!(functions[0].body, [FnStmt::Return(equal)]);
        // No file, no operator.
        let without = library(&[("standard/notEqual.operator.Item.Item.entia", None)]);
        let (codes, _) = program(without, "differ.function.String.String.entia", DIFFER);
        assert_eq!(codes, ["E0255"]);
    }

    #[test]
    fn an_operation_says_what_it_does() {
        // SPEC.md §7.32.1: the word is required, and it must be what the
        // compiler's operation does.
        let missing = library(&[(
            "standard/console/Console.write.operation.entia",
            Some(
                "/// Writes the text and a line break.\nintrinsic operation Console.write(text: \
                 String) {\n}\n",
            ),
        )]);
        assert_eq!(
            missing.problems,
            [format!(
                "standard/console/Console.write.operation.entia: {KIND_MISSING}"
            )]
        );
        let read = library(&[(
            "standard/console/Console.write.operation.entia",
            Some(
                "/// Writes the text and a line break.\nintrinsic read operation \
                 Console.write(text: String) {\n}\n",
            ),
        )]);
        assert_eq!(
            read.problems,
            [
                "standard/console/Console.write.operation.entia: the operation is `read`, and what the \
              compiler provides for it is `immediate`"
            ]
        );
        let library = load();
        assert_eq!(
            library.operation_kind("FileDb", "insert"),
            Some(OperationKind::Atomic)
        );
        assert_eq!(
            library.operation_kind("MemoryDb", "all"),
            Some(OperationKind::Read)
        );
        assert_eq!(
            library.operation_kind("Console", "ask"),
            Some(OperationKind::Immediate)
        );
    }

    #[test]
    fn an_effect_with_atomic_operations_has_a_commit_block() {
        // SPEC.md §7.32.2.
        let without = library(&[(
            "standard/storage/FileDb.effect.entia",
            Some(
                "/// Aggregates kept in one JSON file, `db.json` in the program's folder.\n\
                 intrinsic effect FileDb {\n    supports {\n        console\n    }\n}\n",
            ),
        )]);
        assert_eq!(
            without.problems,
            [
                "standard/storage/FileDb.effect.entia: an effect with `atomic` operations has a `commit { }` \
              block"
            ]
        );
        let extra = library(&[(
            "standard/console/Console.effect.entia",
            Some(
                "/// Text in a terminal: what the program writes, what a person types.\n\
                 intrinsic effect Console {\n    supports {\n        console\n    }\n\n    \
                 commit {\n    }\n}\n",
            ),
        )]);
        assert_eq!(
            extra.problems,
            [
                "standard/console/Console.effect.entia: an effect without `atomic` operations has no \
              `commit` block"
            ]
        );
        let library = load();
        assert!(library.commits("FileDb") && library.commits("MemoryDb"));
        assert!(!library.commits("Console"));
    }

    #[test]
    fn a_body_the_compiler_cannot_apply_is_a_problem() {
        let twice = library(&[(
            "standard/notEqual.operator.Item.Item.entia",
            Some(
                "/// Whether the two differ.\noperator \"/=\"<Item: Value>(a: Item, b: Item): \
                 Bool {\n    return not (a = a)\n}\n",
            ),
        )]);
        assert_eq!(
            twice.problems,
            [
                "standard/notEqual.operator.Item.Item.entia: the body of an operator names each parameter once"
            ]
        );
        assert!(twice.get("notEqual.operator.Item.Item").is_none());
    }

    #[test]
    fn every_file_of_the_folder_is_built_in() {
        let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/../../standard");
        fn walk(folder: &std::path::Path, prefix: &str, out: &mut Vec<String>) {
            for entry in std::fs::read_dir(folder).expect("the standard folder") {
                let entry = entry.expect("an entry");
                let name = entry.file_name().into_string().expect("a name");
                if entry.path().is_dir() {
                    walk(&entry.path(), &format!("{prefix}{name}/"), out);
                } else if name.ends_with(".entia") {
                    out.push(format!("{prefix}{name}"));
                }
            }
        }
        let mut on_disk: Vec<String> = Vec::new();
        walk(std::path::Path::new(folder), "standard/", &mut on_disk);
        on_disk.sort();
        let mut built_in: Vec<&str> = FILES.iter().map(|(path, _)| *path).collect();
        built_in.sort();
        assert_eq!(on_disk, built_in);
    }
}
