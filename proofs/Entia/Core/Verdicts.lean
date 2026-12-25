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

/-- An aggregate or an entity: its constructors, the functions of the
program that make it, the name of the type of one that has no identity yet
(§7.34), its actions and deletions with the types of their parameters, and
its invariants. -/
structure Decl extends Owner where
  creates : List Nat := []
  draft : Name := name
  actionTys : List (List Ty) := []
  rules : List Rule := []
  deriving Inhabited

structure Program where
  env : Env
  fns : List RFunction
  /-- The types of the let slots of each function. -/
  lets : List (List Ty) := []
  /-- The values and choices without an entity in them. -/
  dataNames : List Name := []
  decls : List Decl

mutual
/-- The literals of entities called `n` in an expression, at any depth. -/
def literals (n : Name) : Expr → List Expr
  | .entity m fs ds =>
    (if m = n then [.entity m fs ds] else []) ++ literalsAll n fs ++ literalsDims n ds
  | .param _ | .letVal _ | .bool _ | .int _ | .text _ | .dec _ | .none => []
  | .some e | .shape e _ _ | .field e _ | .neg _ e | .not e | .length e | .trim e | .count e
  | .isInt e | .toInt e | .isNone e | .distinct _ e | .held e | .inCase _ _ _ e | .isCase _ e | .caseOf _ e
  | .entityState e _ | .stateField e _ _ _ => literals n e
  | .list es | .record _ es | .join es | .call _ es => literalsAll n es
  | .withFields e fs => literals n e ++ literalsFields n fs
  | .entityWith .. | .entityMove .. | .listUpdate .. => []
  | .arith _ _ a b | .order _ _ a b | .textBefore _ a b | .equal a b | .itemAt a b | .append a b | .and a b | .or a b
  | .implies a b | .remainder a b | .orElse _ a b | .listFind a _ b | .listRemoveAt a b
  | .listMap a b | .listAll a b => literals n a ++ literals n b
  | .choose a b c => literals n a ++ literals n b ++ literals n c
def literalsAll (n : Name) : List Expr → List Expr
  | [] => []
  | e :: es => literals n e ++ literalsAll n es
def literalsFields (n : Name) : List (Nat × Expr) → List Expr
  | [] => []
  | (_, e) :: es => literals n e ++ literalsFields n es
def literalsDims (n : Name) : List (Nat × List Expr) → List Expr
  | [] => []
  | (_, es) :: ds => literalsAll n es ++ literalsDims n ds
end

/-- The literals of `n` a constructor writes, wherever it does. One that is
kept in a `var` and replaced later counts too. -/
def madeIn (n : Name) : Block → List Expr
  | .ret e => literals n e
  | .letS _ e rest => literals n e ++ madeIn n rest
  | .check _ rest => madeIn n rest
  | .ifS _ thn els rest => madeIn n thn ++ madeIn n els ++ madeIn n rest
  | .loop _ _ _ body rest => madeIn n body ++ madeIn n rest
  | _ => []

namespace Program

def decl (P : Program) (n : Name) : Decl := (P.decls.find? (·.name == n)).getD {}

/-- How entities are made outside an aggregate: by the literals of their
constructors, and handed on by the functions that change none. -/
def making (P : Program) : Making :=
  let M : Making :=
    { owned := fun n => (P.decl n).lists.map fun o => (o.1, o.2.name), dataNames := P.dataNames }
  let starts := P.decls.map fun d => (d.name, (d.creates.flatMap fun k =>
    let body := (P.fns.getD k default).body
    madeIn d.name body ++ (if d.draft = d.name then [] else madeIn d.draft body)).filterMap fun
    | .entity n fs ds => some (M.literal n fs ds)
    | _ => none)
  let fns := P.fns.zipIdx.map fun (f, k) =>
    let sig := P.env.sigs.getD k ([], .bool)
    let lets := P.lets.getD k []
    ((ctxOf sig lets, checkBlock P.env (ctxOf sig lets) sig.2 (fun _ => false) f.body), f)
  ({ M with starts := fun n => (starts.lookup n).getD [] } : Making).settle P.env fns
    ((P.env.sigs.map (·.1.length + 1)).sum + 1) (P.fns.map fun _ => { plain := true })

/-- What the checker follows `n` by. -/
def shape (P : Program) (M : Making) (n : Name) : Shape :=
  { M.shape n (quantOf P.fns (P.fns.length + 1)) with
    made := fun t v => HasTy P.env v t ∧ Outside M v
    typed := fun t v => HasTy P.env v t }

/-- What `n` may be when it was just made; `none` where an owned list of it
is no list of entities or is there twice. -/
def first (P : Program) (M : Making) (n : Name) : Option (List Abs) :=
  if M.closed P.env P.lets P.fns && M.fits P.env n && decide (P.shape M n).lists.Nodup then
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
    infer := fun slots exp e => infer P.env (fun k => (slots k).isSome) ⟨ps, slots⟩ e exp
    expects := fun k => a.lets[k]?
    params := fun args => HasTys P.env args ps }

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
  -- The body reads slot 0 only where slot 1 says that the entity is there.
  let types := [some (.entityRef S.name), some .bool, none,
    act.infer (fun _ => none) none (.param 0)]
  match aBlock fuel (act.shape S) (.ent around :: given) act.body { σ with slots, types } with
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
        return { act' with
          givens := act.givens.map (· ++ path.map (.made ·.2))
          expects := Track.expects act.expects }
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

/-- Every state an aggregate can be in between actions. -/
def Program.found (P : Program) (M : Making) (n : Name) : Option (List Abs) := do
  explore fuel (P.shape M n) ((P.acts M n).map (·.1)) (← P.first M n)

/-- The slots a command keeps something in that may not be made outside,
when those of `held` may not: an aggregate, which its actions change, and
what is read out of one, as the parameters of a command are. -/
def Program.keeps (P : Program) (M : Making) (Γ : Ctx) (held : List Nat) : Block → List Nat
  | .letS k e rest => (if new e then [] else [k]) ++ P.keeps M Γ held rest
  | .agg (.act k ..) rest => k :: P.keeps M Γ held rest
  | .command (some k) _ _ rest => slot k ++ P.keeps M Γ held rest
  | .command none _ _ rest | .check _ rest | .write _ rest | .ask _ _ rest | .deferWrite _ rest
  | .agg (.make ..) rest | .agg (.drop _) rest => P.keeps M Γ held rest
  | .ifS _ a b rest => P.keeps M Γ held a ++ P.keeps M Γ held b ++ P.keeps M Γ held rest
  | .loop _ _ _ body rest | .repeatS body rest => P.keeps M Γ held body ++ P.keeps M Γ held rest
  | .tryS body tag fs rest =>
    P.keeps M Γ held body ++ slot tag ++ fs.flatMap (fun f => slot f.2) ++ P.keeps M Γ held rest
  | .done | .ret _ | .stop | .fail .. => []
where
  new (e : Expr) : Bool := outside M
    (fun e => infer P.env (fun k => (Γ.slots k).isSome) Γ e none)
    (fun k => (Γ.params[k]?).all M.data)
    (fun k => !held.contains k) e
  slot (k : Nat) : List Nat := if (Γ.slots k).any M.data then [] else [k]

/-- Whether every aggregate a command keeps in a new `let` is made outside
(`Program.made_outside`), when `held` is what it keeps that may not be. -/
def Program.keepsNew (P : Program) (M : Making) (Γ : Ctx) (held : List Nat) : Block → Bool
  | .agg (.make _ e) rest => Program.keeps.new P M Γ held e && P.keepsNew M Γ held rest
  | .letS _ _ rest | .check _ rest | .write _ rest | .ask _ _ rest | .deferWrite _ rest
  | .command _ _ _ rest | .agg _ rest => P.keepsNew M Γ held rest
  | .ifS _ a b rest => P.keepsNew M Γ held a && P.keepsNew M Γ held b && P.keepsNew M Γ held rest
  | .loop _ _ _ body rest | .repeatS body rest | .tryS body _ _ rest =>
    P.keepsNew M Γ held body && P.keepsNew M Γ held rest
  | .done | .ret _ | .stop | .fail .. => true

/-- Every slot of `Program.keeps`: each round finds more, or none is left. -/
def Program.held (P : Program) (M : Making) (Γ : Ctx) (b : Block) : Nat → List Nat → List Nat
  | 0, found => found
  | n + 1, found =>
    let more := ((P.keeps M Γ found b).filter (!found.contains ·)).eraseDups
    if more.isEmpty then found else P.held M Γ b n (found ++ more)

/-- The verdicts on an aggregate and everything in it. -/
def Program.verdict (P : Program) (M : Making) (d : Decl) : Option (List Verdict) := do
  let S := P.shape M d.name
  let acts := (P.acts M d.name).map (·.1)
  let first ← P.first M d.name
  let found ← P.found M d.name
  let live ← acts.mapM fun act => do return (act.name, ← lives S act found)
  let rules := (d.rules.filter (!·.data)).map fun r => (r.name, found.all (invariantHolds S r.expr))
  let deeper ← P.below M d.name (distinct (first.map (·.states))) (distinct (found.map (·.states)))
    (P.decls.length + 1) d.name found []
  return Verdict.of d.name [] S found rules ((live.filter (·.2)).map (·.1)) :: deeper

/-- What the checker says of the program; `none` where it cannot follow an
action. -/
def Program.verdicts (P : Program) : Option (List Verdict) :=
  ((P.decls.filter (·.aggregate)).mapM (P.verdict P.making)).map (·.flatten)

/-! ## Proof -/

/-- An argument as a command gives it: of its type, with every entity in it
as its own constructor made it. -/
def Program.Args (P : Program) (args : List Value) (ts : List Ty) : Prop :=
  HasTys P.env args ts ∧ ∀ w ∈ args, Outside P.making w

/-- The aggregates `d` that runs make: what a command keeps in a `let`,
made outside every aggregate (`Program.made_outside`), and what its actions
make of those. -/
inductive Program.Runs (P : Program) (depth : Nat) (d : Decl) : AggVal → Prop
  | make {v : Value} {a : AggVal} :
      HasTy P.env v (.entityRef d.name) → Outside P.making v → v.toAgg = some a → Runs P depth d a
  | act {a a' : AggVal} {act : BodyAction} {ps : List Ty} {args : List Value} :
      Runs P depth d a → (act, .entityRef d.name :: ps) ∈ d.actions.zip d.actionTys →
      FnTy P.env (.entityRef d.name :: ps, .entityRef d.name) ⟨act.name, act.body⟩ →
      P.Args args ps →
      runAction (callFn P.fns depth) d.toREntity act a args = .ok (some a') → Runs P depth d a'

theorem HasTys.length : ∀ {env : Env} {vs : List Value} {ts : List Ty},
    HasTys env vs ts → vs.length = ts.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ h => congrArg (· + 1) (HasTys.length h)

/-- One of the choices `given` lists is true of the arguments. -/
theorem Program.given_holds {P : Program} {args : List Value} {ps : List Ty}
    (h : P.Args args ps) :
    ∃ given ∈ choices (ps.map (Program.given P.making)),
      ∀ R : Real, R.made = (fun t v => HasTy P.env v t ∧ Outside P.making v) →
        HoldAll R given args := by
  obtain ⟨given, hmem, hlen, hall⟩ := choices_mem
    (P := fun i a => ∀ v, args[i]? = some v → ∀ R : Real,
      R.made = (fun t v => HasTy P.env v t ∧ Outside P.making v) → a.Holds R v)
    (xs := ps.map (Program.given P.making)) fun i ys hi => by
      rw [List.getElem?_map] at hi
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨v, hv, hty⟩ := h.1.get ht
      have hout := h.2 v (List.mem_of_getElem? hv)
      by_cases hr : ∃ n, t = .entityRef n
      · obtain ⟨n, rfl⟩ := hr
        obtain ⟨tags, htags, hin⟩ := Making.fresh_tags hty hout
        refine ⟨.born n tags, List.mem_map_of_mem htags, fun w hw R hR => ?_⟩
        rw [hv] at hw; cases hw
        exact ⟨hin, by rw [hR]; exact ⟨hty, hout⟩⟩
      · refine ⟨.made t, ?_, fun w hw R hR => ?_⟩
        · cases t <;> first | exact List.mem_singleton_self _ | exact absurd ⟨_, rfl⟩ hr
        · rw [hv] at hw; cases hw
          show R.made t v
          rw [hR]; exact ⟨hty, hout⟩
  refine ⟨given, hmem, fun R hR k v hv => ?_⟩
  have hk : k < given.length := by
    have := (List.getElem?_eq_some_iff.mp hv).1
    rw [hlen, List.length_map, ← HasTys.length h.1]; exact this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact hall k _ (List.getElem?_eq_getElem hk) v hv R hR

/-- An entity's value is its name with what it holds. -/
theorem HasTy.toAgg {env : Env} {v : Value} {n : Name} {a : AggVal}
    (h : HasTy env v (.entityRef n)) (ha : v.toAgg = some a) : a.toValue n = v := by
  cases h with
  | entity _ _ _ => simp only [Value.toAgg, Option.some.injEq] at ha; subst ha; rfl

/-- What a run makes has the type of its aggregate. -/
theorem Program.Runs.hasTy {P : Program} {depth : Nat} {d : Decl} (hprog : ProgramTy P.env P.fns)
    {a : AggVal} (h : P.Runs depth d a) : HasTy P.env (a.toValue d.name) (.entityRef d.name) := by
  induction h with
  | make hty _ hagg => exact (HasTy.toAgg hty hagg).symm ▸ hty
  | act _ _ hty hargs hrun ih =>
    obtain ⟨_, v, hv, hagg⟩ := runAction_ok hrun
    have := runBody_sound (call_sound hprog depth) hty (.cons ih hargs.1)
    rw [hv] at this
    exact (HasTy.toAgg this hagg).symm ▸ this

/-- What the checker takes of the program is so of each body of `n`. -/
theorem Program.reads {P : Program} {n : Name} {first : List Abs} (depth : Nat)
    (hprog : ProgramTy P.env P.fns) (hf : P.first P.making n = some first)
    (a : BodyAction) (ps : List Ty) :
    Reads ((P.act P.making a ps).shape (P.shape P.making n)) (callFn P.fns depth) := by
  unfold Program.first at hf
  split at hf
  case isFalse => cases hf
  rename_i hall
  simp only [Bool.and_eq_true] at hall
  exact shapeIn_reads (n := P.fns.length + 1) (ps := ps) hprog hall.1.1 hall.1.2

/-- **What a command keeps in a `let` is made outside**: the value of an
expression over parameters without an entity and slots that hold what was
made outside, where the checker says so. -/
theorem Program.made_outside {P : Program} {n : Name} {first : List Abs} {depth : Nat}
    (hprog : ProgramTy P.env P.fns) (hf : P.first P.making n = some first) {Γ : Ctx}
    {d okP okL : Nat → Bool} {params lets : List Value} (hp : HasTys P.env params Γ.params)
    (hl : LetsOk P.env Γ (fun k => d k = true) lets) (hP : Given P.making okP params)
    (hL : Given P.making okL lets) {e : Expr} {v : Value}
    (ho : outside P.making (fun e => infer P.env d Γ e none) okP okL e = true)
    (hv : eval (callFn P.fns depth) params lets e = .ok v) : Outside P.making v := by
  unfold Program.first at hf
  split at hf
  case isFalse => cases hf
  rename_i hall
  simp only [Bool.and_eq_true] at hall
  have hd := hall.1.1
  simp only [Making.closed, Bool.and_eq_true] at hd
  exact outside_eval hd.1 (call_outside hprog hall.1.1 depth) e hP hL
    (.infer (call_sound hprog depth) hp hl) ho hv

/-- **What is made outside is one of the first states.** -/
theorem Program.first_sound {P : Program} {d : Decl} {first : List Abs}
    (hf : P.first P.making d.name = some first) {v : Value}
    (hvty : HasTy P.env v (.entityRef d.name)) (hout : Outside P.making v) {a : AggVal}
    (hagg : v.toAgg = some a) :
    ∃ σ ∈ first, Is (P.shape P.making d.name) d.name σ a := by
  unfold Program.first at hf
  split at hf
  case isFalse => cases hf
  rename_i hall
  cases hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨_, hfit⟩, hnodup⟩ := hall
  obtain ⟨x, hx, hborn⟩ := Making.born_sound (S := P.shape P.making d.name) hfit rfl hvty hout
  exact ⟨_, List.mem_map_of_mem hx, Born.is (r := d.toREntity) hborn hnodup hagg⟩

/-- **Every aggregate a run makes is in one of the states found**
(SPEC.md §7.5). -/
theorem Program.found_sound {P : Program} {d : Decl} {found : List Abs} {depth : Nat}
    (hd : P.decl d.name = d) (hprog : ProgramTy P.env P.fns)
    (h : P.found P.making d.name = some found) {a : AggVal} (ha : P.Runs depth d a) :
    ∃ σ ∈ found, Is (P.shape P.making d.name) d.name σ a := by
  unfold Program.found at h
  obtain ⟨first, hf, h⟩ := Option.bind_eq_some_iff.mp h
  refine explore_sound (r := d.toREntity) (call := callFn P.fns depth)
    (Start := fun a => ∃ σ ∈ first, Is (P.shape P.making d.name) d.name σ a) ?_
    (fun _ h => h) h ?_
  · intro act hact
    obtain ⟨⟨_, ps⟩, hmem, rfl⟩ := List.mem_map.mp hact
    obtain ⟨⟨b, _⟩, _, hb⟩ := List.mem_map.mp hmem
    cases hb
    exact Program.reads depth hprog hf b _
  · induction ha with
    | make hty hout hagg => exact .start (Program.first_sound hf hty hout hagg)
    | @act a a' act ps args hruns hmem _ hargs hrun ih =>
      obtain ⟨given, hg, hholds⟩ := Program.given_holds hargs
      refine Made.act (act := P.act P.making act (.entityRef d.name :: ps)) (given := given)
        ih ?_ hg ⟨fun R hR => hholds R hR, .cons (hruns.hasTy hprog) hargs.1⟩ hrun
      refine List.mem_map.mpr ⟨(_, .entityRef d.name :: ps), ?_, rfl⟩
      exact List.mem_map.mpr ⟨(act, _), by rw [hd]; exact hmem, rfl⟩

/-- **An invariant the checker says always holds is true of every aggregate
a run makes** (SPEC.md §7.4): `verdict` says it holds, and its expression,
read on the aggregate, gives a value; then that value is `true`. -/
theorem Program.verdict_sound {P : Program} {d : Decl} {v : Verdict} {rest : List Verdict}
    {depth : Nat} (hd : P.decl d.name = d) (hprog : ProgramTy P.env P.fns)
    (h : P.verdict P.making d = some (v :: rest)) {r : Rule} (hr : r ∈ d.rules)
    (hdata : r.data = false) (hall : ∀ b, (r.name, b) ∈ v.invariants → b = true)
    {a : AggVal} (ha : P.Runs depth d a) {w : Value}
    (hw : eval (callFn P.fns depth) [a.toValue d.name] [] r.expr = .ok w) : w = .bool true := by
  unfold Program.verdict at h
  obtain ⟨first, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨found, hfound, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨live, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨deeper, _, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [pure, Option.some.injEq, List.cons.injEq] at h
  obtain ⟨rfl, _⟩ := h
  have hinv : found.all (invariantHolds (P.shape P.making d.name) r.expr) = true :=
    hall _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hdata]⟩, rfl⟩)
  obtain ⟨σ, hσ, _, R, Z, hroot, hrel, _⟩ := Program.found_sound hd hprog hfound ha
  have hquant := (Program.reads depth hprog hf default []).ok
  have := aEval_sound hrel.known hquant r.expr [.root] [] (v := w)
    (HoldAll.cons (show AVal.root.Holds R (a.toValue d.name) from hroot.symm)
      fun _ _ h => by simp at h)
    (fun _ _ h => by simp at h) hw
  rw [show aEval (σ.known (P.shape P.making d.name)) [.root] [] r.expr = .bool true by
    simpa [invariantHolds] using List.all_eq_true.mp hinv σ hσ] at this
  exact this

/-- **A rule that `eachHolds` finds true in every state is true of every
entity in the owned list**, whatever aggregate of `d` a run makes. -/
theorem Program.each_sound {P : Program} {d : Decl} {found : List Abs} {depth l f : Nat}
    (hd : P.decl d.name = d) (hprog : ProgramTy P.env P.fns)
    (h : P.found P.making d.name = some found)
    (hl : (P.shape P.making d.name).lists[l]? = some f) {rule : Expr}
    (hall : found.all (eachHolds (P.shape P.making d.name) l rule) = true)
    {a : AggVal} (ha : P.Runs depth d a) {e : Value} (he : e ∈ (a.fields.getD f .none).items)
    {w : Value} (hw : eval (callFn P.fns depth) [e] [] rule = .ok w) : w = .bool true := by
  obtain ⟨σ, hσ, _, R, Z, hroot, hrel, hhas⟩ := Program.found_sound hd hprog h ha
  have hidx : (P.shape P.making d.name).lists.idxOf? f = some l := by
    have hlt := (List.getElem?_eq_some_iff.mp hl).1
    cases hi : (P.shape P.making d.name).lists.idxOf? f with
    | none => 
      have hi : ∀ x ∈ (P.shape P.making d.name).lists, ¬x = f := by simpa [List.idxOf?] using hi
      exact absurd rfl (hi f (List.mem_of_getElem? hl))
    | some m =>
      have hm := idxOf?_get hi
      exact congrArg some (nodup_get hhas.nodup hm hl)
  have hin := (hrel.known.lists f (σ.present l) (by simp [Abs.known, hidx])).1 e
    (by simpa [hroot, AggVal.toValue, Value.toEnt] using he)
  obtain ⟨tags, ht, hin⟩ := hin
  obtain ⟨first, hf, _⟩ := Option.bind_eq_some_iff.mp (show (P.first P.making d.name).bind _ = _ from h)
  have hquant := (Program.reads depth hprog hf default []).ok
  have := aEval_sound (R := ⟨.entity "" [] [], fun _ => 0, fun _ _ => True⟩)
    (K := { states := [], lists := fun _ => none, quant := (P.shape P.making d.name).quant })
    ⟨⟨_, _, _, rfl, rfl⟩, fun _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
    hquant rule [.ent tags] [] (v := w) (HoldAll.cons hin fun _ _ h => by simp at h)
    (fun _ _ h => by simp at h) hw
  have hr : aEval (Known.mk [] (fun _ => none) (P.shape P.making d.name).quant (fun _ => none) {}
      fun _ => none) [.ent tags] [] rule = .bool true := by
    have := List.all_eq_true.mp hall σ hσ
    exact of_decide_eq_true (List.all_eq_true.mp this tags ht)
  rw [hr] at this
  exact this

end Entia.States
