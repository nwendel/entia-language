import Entia.Core.VerifyAction

/-!
# The invariants of entities at any depth (SPEC.md §7.45.3, §7.45.7)

`Entia.Verify.actionStep` proves, in the one step of a change action, the
invariants of the aggregate (`goals`) and of every entity of every owned
list at any depth (`entityGoals`) on the whole aggregate the action makes,
assuming them of the aggregate before (`entityHolds`). This file states
what that step means for entities: `entity_rules_sound`.

**Open obligation** (tracked in PLAN.md step 4, like a failing test): the
proof. It needs the simulation of the step's lists at any depth
(`eachItem_sim`, `sim_atStep` in `Entia/Core/VerifyAction.lean`, both
open too) and the reading of an `EntityRuleAt` as the prover reads it
(`EntityRulesTrue`).

TRUSTED DEFINITIONS: `entAt`, `EntRuleOn`, `EntityRulesTrue`,
`EntityStepValid`. Review them like spec text.
-/

namespace Entia.Verify
open Entia.Core Entia.Run

/-- The entity at `chain` (a position per list, from 0) down `path`
inside entity `x`, whose owned lists are `lists`. -/
def entAt : List (Nat × REntity) → Ent → List Nat → List Nat → Option Ent
  | _, x, [], [] => some x
  | lists, x, l :: p, i :: ch =>
    match lists[l]? with
    | some (f, e) =>
      match (x.items f)[i]? with
      | some v => entAt e.lists v.toEnt p ch
      | none => none
    | none => none
  | _, _, [], _ :: _ => none
  | _, _, _ :: _, [] => none

/-- Invariant `rule` holds for entity `x`: its fields, and the tests of
its own states (§7.45.2). -/
def EntRuleOn (evalI : List Value → List Value → Expr → Option Value) (r : RAggregate)
    (rule : DataRule) (x : Ent) : Prop :=
  evalI (x.fields ++ rule.tests.map fun t => Value.bool (evalOn r ⟨x.fields, x.dims⟩ none t)) []
    rule.expr = some (.bool true)

/-- The invariant `g` speaks of holds, with the step's parameters and let
slots: for every entity of the list `g.list` and every entity down
`g.path` (after its first list, which `g.list` is) of it. `rules` gives
the invariants of each entity type by name. -/
def EntityRulesTrue (evalI : List Value → List Value → Expr → Option Value) (r : RAggregate)
    (rules : Name → List DataRule) (params lets : List Value) (g : EntityRuleAt) : Prop :=
  ∃ list, evalI params lets g.list = some list ∧
    ∀ v ch x, v ∈ list.items →
      entAt (r.lists.getD (g.path.headD 0) default).2.lists v.toEnt g.path.tail ch = some x →
      EntRuleOn evalI r ((rules g.entity).getD g.rule default) x

/-- What the prover proves of the entity invariants of a step, beside
`StepValid`: for all parameters, when what the step requires and the
invariants before it are true, then after its body either `ok` is false
or the invariants of every entity are true. -/
def EntityStepValid (evalI : List Value → List Value → Expr → Option Value) (r : RAggregate)
    (T : Nat → Value → Prop) (rules : List DataRule) (erules : Name → List DataRule)
    (step : PStep) : Prop :=
  ∀ params : List Value, (∀ i v, params[i]? = some v → T i v) →
    (∀ e, e ∈ step.requires → evalI params [] e = some (.bool true)) →
    (∀ h, h ∈ step.holds → RuleTrue evalI rules params [] h) →
    (∀ h, h ∈ step.entityHolds → EntityRulesTrue evalI r erules params [] h) →
    ∀ lets, runSs evalI params [] step.body = some lets →
      lets[step.ok]? = some (.bool true) →
      ∀ g, g ∈ step.entityGoals → EntityRulesTrue evalI r erules params lets g

/-- Every entity at any depth inside aggregate `a` keeps the invariants
of its type. -/
def EntitiesGood (evalI : List Value → List Value → Expr → Option Value) (r : RAggregate)
    (erules : Name → List DataRule) (a : AggVal) : Prop :=
  ∀ path e ch x, entityAt r.lists path = some e →
    entAt r.lists ⟨"", a.fields, a.dims⟩ path ch = some x →
    ∀ rule, rule ∈ erules e.name → EntRuleOn evalI r rule x

/-- **A proved change action keeps the invariants of the entities at any
depth** (§7.45.7). When the step of the action is valid for the
aggregate's invariants and for its entities' (what the prover proves),
and every entity inside the aggregate before the action and inside the
arguments keeps its invariants, then so does every entity inside the
aggregate after the action, as `execD` runs it.

What it takes from elsewhere is what `action_sound` takes, and that the
entities inside the arguments keep their invariants (`hargs`). -/
theorem entity_rules_sound (call : Nat → List Value → Except Failure Value)
    (evalI : List Value → List Value → Expr → Option Value) (hI : Agrees call evalI)
    (T : Nat → Value → Prop) (FO : Nat → Value → Prop) (r : RAggregate) (fields : List Ty)
    (ok : Nat) (act : RAction) (d : DAction) (invariants : List LExpr) (rules : List DataRule)
    (erules : Name → List DataRule) (a a' : AggVal) (args : List Value)
    (hdel : act.delete = false)
    (hfit : actionFits r fields args.length ok d = true)
    (hplain : rulesPlain r.dims.length rules = true)
    (hflen : a.fields.length = fields.length) (hdlen : a.dims.length = r.dims.length)
    (hwf : ∀ i dim, r.dims[i]? = some dim → stateOf a.dims i < dim.states.length)
    (hlist : ∀ f t, fields.getD f .bool = .list t → ∃ items, a.fields.getD f .none = .list items)
    (hfoa : ∀ f, FO f (a.fields.getD f .none))
    (hents : ∀ l v, v ∈ r.entities a l → v.toEnt.toValue = v)
    (hpres : ∀ args' s cur cur', execS r a args' s cur = .ok cur' →
      (∀ f, FO f (cur.fields.getD f .none)) → ∀ f, FO f (cur'.fields.getD f .none))
    (hinvs : ∀ x, x ∈ invariants → evalOn r a none x = true)
    (hrules : ∀ rule, rule ∈ rules → RuleOn evalI r rule a)
    (hbefore : EntitiesGood evalI r erules a)
    (hargs : ∀ k, k < args.length → ∀ path e ch x, entityAt r.lists path = some e →
      entAt e.lists (Run.arg args k).toEnt [] ch = some x →
      ∀ rule, rule ∈ erules e.name → EntRuleOn evalI r rule x)
    (hTP : ∀ i v, (stepParams r a args d)[i]? = some v → T i v)
    (hTU : ∀ j k v, (stepDs (actionCtx r fields args.length ok d) d.body []).2[j]? = some k →
      KindOk FO k v → T ((stepParams r a args d).length + j) v)
    (hvalid : StepValid evalI T rules (actionStep r fields args.length ok act d invariants rules
      (fun nm => (erules nm).length)))
    (hevalid : EntityStepValid evalI r T rules erules
      (actionStep r fields args.length ok act d invariants rules (fun nm => (erules nm).length)))
    (hrun : execD call r act d a args = .ok (some a')) :
    EntitiesGood evalI r erules a' := by
  sorry

end Entia.Verify
