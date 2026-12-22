import Entia.Core.VerifyAction

/-!
# A proved constructor makes an aggregate for which the invariants hold (SPEC.md §7.44.2)

A constructor reads its rules on data, works its values out (`prepareCreate`)
and makes the aggregate from its parameters and those values
(`Entia.Run.create`, §7.25.1). This file proves that when the step of the
constructor (`Entia.Verify.createStep`) is valid, every invariant that reads
data holds for that aggregate (`create_sound`).
-/

namespace Entia.Verify
open Entia.Core Entia.Run

/-- A constructor the steps read right: every field is one of its `n`
parameters or one of the `m` values after them, an option field one of its
parameters (§7.25.1). -/
def createFits (n m : Nat) (c : RCreate) : Bool :=
  c.fields.all fun
    | .param p => p < n + m
    | .some p => p < n
    | _ => false

section
variable (call : Nat → List Value → Except Failure Value)
variable (evalI : List Value → List Value → Expr → Option Value)

/-- The values of a constructor, as the step works them out. -/
theorem workLets_run (hI : Agrees call evalI) (args : List Value) :
    ∀ (es : List Expr) (L L' : List Value), workLets call args L es = .ok L' →
      runSs evalI args L ((es.zipIdx L.length).map fun (e, k) => SStmt.letS k e) = some L' ∧
        ∃ vs, L' = L ++ vs ∧ vs.length = es.length
  | [], L, L', h => by
    simp only [workLets, Except.ok.injEq] at h
    subst h
    exact ⟨by simp [runSs], [], by simp, rfl⟩
  | e :: rest, L, L', h => by
    simp only [workLets, bind, Except.bind] at h
    cases hv : eval call args L e with
    | error f => simp [hv] at h
    | ok v =>
      simp only [hv] at h
      obtain ⟨hrun, vs, rfl, hvs⟩ := workLets_run hI args rest (L ++ [v]) L' h
      refine ⟨?_, v :: vs, by simp, by simp [hvs]⟩
      simp only [List.zipIdx_cons, List.map_cons]
      rw [runSs_let _ _ _ _ _ _ _ (hI.same hv), setSlot_end]
      simpa using hrun

/-- What a constructor that worked its values out went through. -/
theorem prepareCreate_ok (d : DCreate) (args lets : List Value)
    (h : prepareCreate call d args = .ok lets) :
    (∀ e, e ∈ d.rules.map (·.2) → eval call args [] e = .ok (.bool true)) ∧
      workLets call args [] d.lets = .ok lets := by
  simp only [prepareCreate, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i held hheld
    split at h
    · rename_i hb
      refine ⟨?_, h⟩
      intro e he
      obtain ⟨⟨name, e'⟩, hm, rfl⟩ := List.mem_map.mp he
      obtain ⟨y, hy, hf⟩ := mapM_ok_mem _ _ _ hheld (name, e') hm
      cases hev : eval call args [] e' with
      | error f => simp [hev] at hf
      | ok v =>
        cases v <;> simp [hev, pure, Except.pure] at hf
        rename_i b
        subst hf
        have : (name, b) ∉ held.filter fun (_, b) => !b := by
          simp only [List.isEmpty_iff] at hb
          simp [hb]
        cases b
        · exact absurd (List.mem_filter.mpr ⟨hy, rfl⟩) this
        · rfl
    · cases h

/-- The way to a return holds (§7.57) where each of its conditions is
`true`. -/
theorem eval_way (params lets : List Value) :
    ∀ path : List Nat, (∀ k ∈ path, lets[k]? = some (.bool true)) →
      eval call params lets (wayExpr path) = .ok (.bool true)
  | [], _ => by simp [wayExpr, eval]
  | [k], h => by
    have hk := h k (by simp)
    simp [wayExpr, eval, hk]
  | k :: k' :: rest, h => by
    have hk := h k (by simp)
    have ih := eval_way params lets (k' :: rest) (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [wayExpr] at ih ⊢
    simp [eval, hk, ih, bind, Except.bind, pure, Except.pure]

/-- `workLets` puts one value after the ones before for each expression. -/
theorem workLets_prefix (args : List Value) :
    ∀ (es : List Expr) (L L' : List Value), workLets call args L es = .ok L' →
      ∃ vs, L' = L ++ vs ∧ vs.length = es.length
  | [], L, L', h => by
    simp only [workLets, Except.ok.injEq] at h
    exact ⟨[], by simp [h], rfl⟩
  | e :: rest, L, L', h => by
    simp only [workLets, bind, Except.bind] at h
    cases hv : eval call args L e with
    | error f => simp [hv] at h
    | ok v =>
      simp only [hv] at h
      obtain ⟨vs, rfl, hvs⟩ := workLets_prefix args rest (L ++ [v]) L' h
      exact ⟨v :: vs, by simp, by simp [hvs]⟩

/-- What the values of a return whose way held (§7.57) went through: they
are worked out as `workLets` does, and every condition on the way from
`L` on is `true`. -/
theorem workWay_ok (args : List Value) (path : List Nat) :
    ∀ (es : List Expr) (L L' : List Value), workWay call args path L es = .ok (some L') →
      workLets call args L es = .ok L' ∧
        ∀ k ∈ path, L.length ≤ k → L'[k]? = some (.bool true)
  | [], L, L', h => by
    simp only [workWay] at h
    split at h
    · rename_i hall
      simp only [Except.ok.injEq, Option.some.injEq] at h
      subst h
      refine ⟨by simp [workLets], fun k hk h1 => ?_⟩
      have := List.all_eq_true.mp hall k hk
      simp at this
      omega
    · simp at h
  | e :: rest, L, L', h => by
    simp only [workWay, bind, Except.bind] at h
    cases hv : eval call args L e with
    | error f => simp [hv] at h
    | ok v =>
      simp only [hv] at h
      have hrun : workLets call args L (e :: rest) = workLets call args (L ++ [v]) rest := by
        simp [workLets, bind, Except.bind, hv]
      by_cases hc : (path.contains L.length && !isTrue v) = true
      · rw [if_pos hc] at h
        simp [pure, Except.pure] at h
      · rw [if_neg hc] at h
        obtain ⟨hw, hk⟩ := workWay_ok args path rest (L ++ [v]) L' h
        refine ⟨by rw [hrun]; exact hw, ?_⟩
        intro k hkp h1
        by_cases hkl : k = L.length
        · subst hkl
          have htrue : isTrue v = true := by
            cases ht : isTrue v
            · simp [ht] at hc
              exact absurd hkp hc
            · rfl
          obtain ⟨vs, rfl, _⟩ := workLets_prefix call args rest (L ++ [v]) L' hw
          simp [isTrue_eq htrue]
        · exact hk k hkp (by simp; omega)

/-- A return whose way held (§7.57), from no values: its values are
`workLets`'s and every condition on its way is `true`. -/
theorem workWay_way (args : List Value) (path : List Nat) (es : List Expr) (L' : List Value)
    (h : workWay call args path [] es = .ok (some L')) :
    workLets call args [] es = .ok L' ∧ ∀ k ∈ path, L'[k]? = some (.bool true) := by
  obtain ⟨hw, hk⟩ := workWay_ok call args path es [] L' h
  exact ⟨hw, fun k hkp => hk k hkp (by simp)⟩

/-- The return `pickCreate` picks (§7.57) is one of those it tries; its
values are `workLets`'s and every condition on its way is `true`. -/
theorem pickCreate_ok (ds : List DCreate) (args : List Value) :
    ∀ (cs : List Nat) (c' : Nat) (lets : List Value),
      pickCreate call ds args cs = .ok (some (c', lets)) →
        c' ∈ cs ∧ workLets call args [] (ds.getD c' {}).lets = .ok lets ∧
          ∀ k ∈ (ds.getD c' {}).path, lets[k]? = some (.bool true)
  | [], _, _, h => by simp [pickCreate] at h
  | c :: rest, c', lets, h => by
    simp only [pickCreate, bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i r hr
      cases r with
      | some L =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hw, hk⟩ := workWay_way call args _ _ _ hr
        exact ⟨by simp, hw, hk⟩
      | none =>
        obtain ⟨hm, hw, hk⟩ := pickCreate_ok ds args rest c' lets h
        exact ⟨List.mem_cons_of_mem _ hm, hw, hk⟩

/-- A constructor whose rules held (`prepareCreate` with no values) and
whose values are worked out has them from `prepareCreate`. -/
theorem prepareCreate_lets (d : DCreate) (args held lets : List Value)
    (hrules : prepareCreate call { d with lets := [] } args = .ok held)
    (hwork : workLets call args [] d.lets = .ok lets) :
    prepareCreate call d args = .ok lets := by
  simp only [prepareCreate, bind, Except.bind] at hrules ⊢
  split at hrules
  · cases hrules
  · split at hrules
    · rename_i hb
      rw [if_pos hb]
      exact hwork
    · cases hrules

/-- **What a constructor step that ran went through** (§7.25.1, §7.57):
when `runStepD` makes an aggregate with constructor `c`, it made it with
one of `c`'s returns `c'` from the values `prepareCreate` works out for
`c'`, with every condition on the way to `c'` `true`: the hypotheses
`hprep` and `hway` of `create_sound` for `c'`. -/
theorem runStepD_create (program : List RAggregate) (data : List (List DAction))
    (cdata : List (List DCreate)) (store store' : Store) (t : Traced) (bind aggregate c : Nat)
    (args : List Value)
    (h : runStepD call program data cdata store (.create bind aggregate c args) = .ok (store', t)) :
    ∃ c' lets, c' ∈ c :: ((cdata.getD aggregate []).getD c {}).next ∧
      prepareCreate call ((cdata.getD aggregate []).getD c' {}) args = .ok lets ∧
      (∀ k ∈ ((cdata.getD aggregate []).getD c' {}).path, lets[k]? = some (.bool true)) ∧
      runStep program store (.create bind aggregate c' (args ++ lets)) = .ok (store', t) := by
  simp only [runStepD] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
    · rename_i c' lets hpick
      split at h
      · cases h
      · rename_i held hrules
        obtain ⟨hm, hw, hk⟩ := pickCreate_ok call _ args _ c' lets hpick
        exact ⟨c', lets, hm, prepareCreate_lets call _ args held lets hrules hw, hk, h⟩

/-- **A proved constructor makes an aggregate for which the invariants
hold** (§7.44.2): when the step of a constructor is valid (what the prover
proves) and the constructor's rules hold and its values are worked out
(`prepareCreate`), every invariant that reads data holds for the aggregate
it makes. For a return of a constructor with `if` (§7.57) the conditions on
the way to it are `true` (`hway`, what `workWay` checks). -/
theorem create_sound (hI : Agrees call evalI) (T : Nat → Value → Prop) (r : RAggregate)
    (dims : Nat) (rules : List DataRule) (c : RCreate) (d : DCreate) (args lets : List Value)
    (hfit : createFits args.length d.lets.length c = true)
    (hplain : rulesPlain dims rules = true)
    (hT : ∀ i v, args[i]? = some v → T i v)
    (hprep : prepareCreate call d args = .ok lets)
    (hway : ∀ k ∈ d.path, lets[k]? = some (.bool true))
    (hvalid : StepValid evalI T rules (createStep dims rules args.length c d none)) :
    ∀ rule, rule ∈ rules → RuleOn evalI r rule (create c (args ++ lets)) := by
  intro rule hrule
  obtain ⟨hreq, hwork⟩ := prepareCreate_ok call d args lets hprep
  obtain ⟨hrun, vs, hvs, hlen⟩ := workLets_run call evalI hI args d.lets [] lets hwork
  simp only [List.nil_append] at hvs
  subst hvs
  let L := lets ++ [Value.bool true]
  have hbody : runSs evalI args [] (createStep dims rules args.length c d none).body = some L := by
    show runSs evalI args []
      (d.lets.zipIdx.map (fun (e, k) => SStmt.letS k e) ++ [.letS d.lets.length (wayExpr d.path)]) = _
    rw [runSs_append]
    have hrun' : runSs evalI args [] (d.lets.zipIdx.map fun (e, k) => SStmt.letS k e) = some lets := by
      simpa using hrun
    rw [hrun']
    simp only []
    rw [runSs_let _ _ _ _ _ _ _ (hI.same (eval_way call args lets d.path hway)), ← hlen,
      setSlot_end]
    simp [runSs, L]
  have hok : L[(createStep dims rules args.length c d none).ok]? = some (.bool true) := by
    show (lets ++ [Value.bool true])[d.lets.length]? = _
    rw [← hlen]
    simp
  obtain ⟨i, hi, hmem⟩ := rulesAt_mem dims rules (c.fields.map (createField args.length))
    (fun d => .int ((c.start.getD d (0, [])).1)) rule hrule
  have := hvalid args hT
    (fun e he => hI.same (hreq e (by simpa [createStep] using he)))
    (by simp [createStep]) L hbody hok _
    (show _ ∈ (createStep dims rules args.length c d none).goals from hmem)
  obtain ⟨vals, hvals, htrue⟩ := this
  replace hvals : argsI evalI args L (c.fields.map (createField args.length) ++ rule.tests.map
      fun t => (testExpr dims (fun d => .int ((c.start.getD d (0, [])).1)) t).getD (.bool false)) =
      some vals := hvals
  rw [hi] at htrue
  have hfields : argsI evalI args L (c.fields.map (createField args.length)) =
      some (c.fields.map (·.eval (args ++ lets) .none)) := by
    apply argsI_map call evalI hI
    intro v hv
    have := List.all_eq_true.mp hfit v hv
    cases v with
    | param p =>
      have hp : p < args.length + lets.length := by simpa [hlen] using this
      by_cases hpa : p < args.length
      · simp [createField, hpa, eval, Val.eval, arg, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left hpa]
        simp [hpa]
      · have hk : p - args.length < lets.length := by omega
        simp only [createField, hpa, ↓reduceIte, eval, Val.eval, arg, L]
        rw [List.getElem?_append_left hk, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega)]
        simp [List.getElem?_eq_getElem hk]
    | some p =>
      have hp : p < args.length := by simpa using this
      simp [createField, eval, Val.eval, arg, List.getD_eq_getElem?_getD, hp, bind, Except.bind,
        pure, Except.pure]
      rw [List.getElem?_append_left hp]
      simp [hp]
    | appended p => simp at this
    | removed p => simp at this
  have htests := tests_eval call evalI hI args L r (create c (args ++ lets)) dims
    (fun d => .int ((c.start.getD d (0, [])).1))
    (by
      intro d _
      simp only [eval, create, stateOf, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases c.start[d]? <;> simp)
    rule.tests (List.all_eq_true.mp hplain rule hrule)
  have := argsI_append evalI args L _ _ _ _ hfields htests
  rw [this] at hvals
  simp only [Option.some.injEq] at hvals
  subst hvals
  exact htrue

end

end Entia.Verify
