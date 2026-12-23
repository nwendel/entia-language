import Entia.Core.Commands
import Entia.Core.StateMade
import Entia.Core.Track

/-!
# What the state checker says of a program (SPEC.md §7.4–§7.9, §11)

`Program.verdicts` says of every aggregate, and of the entities along every
path of owned lists, the states they can be in, whether each invariant over
states always holds, and which actions and deletions can succeed. The
checker in the compiler (`crates/entia_check/src/model.rs`) says the same,
and the conformance suite compares the two on every program.
-/

namespace Entia.States
open Entia.Core Entia.Run Entia.Types

/-- An invariant of an aggregate or an entity, on it as parameter 0; one
that reads data is for the prover (§7.44). -/
structure Rule where
  name : Name
  expr : Expr
  data : Bool := false
  deriving Inhabited

/-- An aggregate or an entity: its bodies, the types of their parameters,
and its invariants. -/
structure Decl extends Owner where
  createTys : List (List Ty) := []
  actionTys : List (List Ty) := []
  rules : List Rule := []
  deriving Inhabited

structure Program where
  env : Env
  fns : List RFunction
  decls : List Decl

/-- Every expression a body returns. -/
def returnsOf : Block → List Expr
  | .ret e => [e]
  | .letS _ _ rest => returnsOf rest
  | .check _ _ _ rest => returnsOf rest
  | .ifS _ thn els rest => returnsOf thn ++ returnsOf els ++ returnsOf rest
  | .loop _ _ _ body rest => returnsOf body ++ returnsOf rest
  | _ => []

namespace Program

def decl (P : Program) (n : Name) : Decl := (P.decls.find? (·.name == n)).getD {}

/-- How entities are made outside an aggregate: by the literals of their
constructors, and handed on by the functions that change none. -/
def making (P : Program) : Making :=
  let M : Making :=
    { plain := fun _ => true, owned := fun n => (P.decl n).lists.map fun o => (o.1, o.2.name) }
  let starts := P.decls.map fun d => (d.name, (d.creates.flatMap (returnsOf ·.body)).filterMap fun
    | .entity n fs ds => some (M.literal n fs ds)
    | _ => none)
  ({ M with starts := fun n => (starts.lookup n).getD [] } : Making).settle P.fns
    (P.fns.length + 1)

/-- What the checker follows `n` by. -/
def shape (P : Program) (M : Making) (n : Name) : Shape :=
  { M.shape n (quantOf P.fns (P.fns.length + 1)) with }

/-- What `n` may be when it was just made; `none` where a constructor does
more than put together what it is given. -/
def first (P : Program) (M : Making) (n : Name) : Option (List Abs) :=
  if M.closed P.fns && (P.decl n).creates.all fun c => plainBlock M c.body then
    some (P.shape M n).first
  else none

/-- What may be known of an argument of type `t`: an entity is as its own
constructor made it. -/
def given (M : Making) : Ty → List AVal
  | .entityRef n => (M.tags n).map (.born n)
  | t => [.made t]

/-- An action on parameters of the types `ps`, the first its aggregate. -/
def act (P : Program) (M : Making) (a : BodyAction) (ps : List Ty) : Act :=
  { toBodyAction := a, givens := choices ((ps.drop 1).map (given M)),
    infer := fun slots e => infer P.env (fun k => (slots k).isSome) ⟨ps, slots⟩ e none }

/-- The actions of `n` and then its deletions. -/
def acts (P : Program) (M : Making) (n : Name) : List (Act × List Ty) :=
  let d := P.decl n
  (d.actions.zip d.actionTys).map fun (a, ps) => (P.act M a ps, ps)

end Program

/-- How many steps the search for states may take. -/
def fuel : Nat := 1000000

/-- Whether an action or a deletion ends well from some of the states. -/
def lives (S : Shape) (act : Act) (found : List Abs) : Option Bool :=
  let runs := fun σ => collect (fun given => aAction fuel S { act with delete := false } given σ)
    act.givens
  (collect runs found).map (!·.isEmpty)

/-- Everything `step` gets to from the first list, the second seen. -/
def reach {α : Type} [DecidableEq α] (step : α → Option (List α)) :
    Nat → List α → List α → Option (List α)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | n + 1, x :: todo, seen =>
    if x ∈ seen then reach step n todo seen
    else match step x with
      | some next => reach step n (next ++ todo) (x :: seen)
      | none => none

/-- One run of an action's body that follows an entity (`Track.block`): the
aggregate is in the states `around` before it, the entity is `σ` or, when
not `there`, not in it yet. It gives each of them after. -/
def followOnce (S : Shape) (all : List (List Nat)) (there : Bool) (around : List Nat) (σ : Abs)
    (act : Act) (given : List AVal) : Option (List (List Nat × Abs)) :=
  let slots := [if there then .root else .any, .bool there, .any, .ent around]
  match aBlock fuel (act.shape S) (.ent around :: given) act.body { σ with slots } with
  | none => none
  | some ends => collect (fun o =>
      match o.2 with
      | none | some (.bool false) => some []
      | some .root =>
        -- The states the aggregate is in after it, where they are known.
        some (match o.1.slots.getD (Track.at_ 0) .any with
          | .ent after => [(after, o.1.rest)]
          | _ => all.map (·, o.1.rest))
      | _ => none) ends

/-- Every state one entity of an aggregate can be in, with the states of
the aggregate then: `starts` are those it starts in and `all` those it can
be in. -/
def follow (S : Shape) (acts : List Act) (first : List Abs) (starts all : List (List Nat)) :
    Option (List (List Nat × Abs)) :=
  let step := fun there (x : List Nat × Abs) => collect (fun act =>
    collect (followOnce S all there x.1 x.2 act) act.givens) acts
  let gone : Abs := { states := [], lists := S.lists.map fun _ => {} }
  match collect (fun around => step false (around, gone)) all with
  | none => none
  | some births => reach (step true) fuel (starts.flatMap (fun s => first.map (s, ·)) ++ births) []

/-- Whether a rule of the entities of owned list `l` is true of each. -/
def eachHolds (S : Shape) (l : Nat) (inv : Expr) (σ : Abs) : Bool :=
  (σ.present l).all fun tags =>
    aEval { states := [], lists := fun _ => none, quant := S.quant } [.ent tags] [] inv = .bool true

/-- What the checker says of an aggregate, or of the entities along a path
of owned lists of it (SPEC.md §11). -/
structure Verdict where
  /-- The aggregate. -/
  name : Name
  /-- The fields that are the owned lists on the way. -/
  path : List Nat
  states : List (List Nat)
  /-- Per owned list, the states its entities can be in. -/
  entities : List (List (List Nat))
  invariants : List (Name × Bool)
  live : List Name

def Verdict.of (name : Name) (path : List Nat) (S : Shape) (found : List Abs)
    (invariants : List (Name × Bool)) (live : List Name) : Verdict :=
  { name, path, invariants, live, states := distinct (found.map (·.states))
    entities := (List.range S.lists.length).map fun l => distinct (found.flatMap (·.present l)) }

/-- The verdicts on the entities in the lists of `n`, itself found in the
states `found` at the end of `path`, and on those in theirs. `none` where the
checker cannot follow an action. -/
def Program.below (P : Program) (M : Making) (agg : Name) (starts all : List (List Nat)) :
    Nat → Name → List Abs → List (Down × Ty) → Option (List Verdict)
  | 0, _, _, _ => none
  | n + 1, name, found, path => do
    let owner := P.shape M name
    let each ← (P.decl name).lists.zipIdx.mapM fun ((f, e), l) => do
      let path := path ++ [(⟨f, e.key⟩, ((P.env.entities e.name).getD []).getD e.key .bool)]
      let S := P.shape M e.name
      let acts ← ((P.acts M agg).filter (!·.1.delete)).mapM fun (act, ps) => do
        let body ← Track.block { path := path.map (·.1), params := ps.length } act.body
        let act' := P.act M { act.toBodyAction with body } (ps ++ path.map (·.2))
        return { act' with givens := act.givens.map (· ++ path.map (.made ·.2)) }
      let states ← follow S acts (← P.first M e.name) starts all
      let mine := states.map (·.2)
      -- A rule may be read on the entities of the list in the states of
      -- what owns it, or on the one entity followed: each knows something
      -- the other does not.
      let rules := ((P.decl e.name).rules.filter (!·.data)).map fun r =>
        (r.name, found.all (eachHolds owner l r.expr) || mine.all (invariantHolds S r.expr))
      let deeper ← P.below M agg starts all n e.name mine path
      return Verdict.of agg (path.map (·.1.field)) S mine rules [] :: deeper
    return each.flatten

/-- The verdicts on an aggregate and everything in it. -/
def Program.verdict (P : Program) (M : Making) (d : Decl) : Option (List Verdict) := do
  let S := P.shape M d.name
  let acts := (P.acts M d.name).map (·.1)
  let first ← P.first M d.name
  let found ← explore fuel S acts first
  let live ← acts.mapM fun act => do return (act.name, ← lives S act found)
  let rules := (d.rules.filter (!·.data)).map fun r => (r.name, found.all (invariantHolds S r.expr))
  let deeper ← P.below M d.name (distinct (first.map (·.states))) (distinct (found.map (·.states)))
    (P.decls.length + 1) d.name found []
  return Verdict.of d.name [] S found rules ((live.filter (·.2)).map (·.1)) :: deeper

/-- What the checker says of the program; `none` where it cannot follow an
action. -/
def Program.verdicts (P : Program) : Option (List Verdict) :=
  ((P.decls.filter (·.aggregate)).mapM (P.verdict P.making)).map (·.flatten)

end Entia.States
