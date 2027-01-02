/-!
# What a function that is given needs (SPEC.md §7.46.25)

A function that takes a function is, for what it does with that one, a row of calls: each
with something, and what comes after is made from what the call gives. What it is given may
stop at some arguments (a rule that does not hold there, a position that is not in a list).
The proofs ask what it needs at the calls that the body makes, and nowhere else: that is
enough for the whole to have a result, and no less is.
-/

namespace Entia.Given

/-- What a body does with the function it is given: it is done, or calls it with `a` and
goes on with what that gives. -/
inductive Calls (α β γ : Type) where
  | done (result : γ)
  | call (a : α) (next : β → Calls α β γ)

/-- The result of the body with `f`, where `none` is a run that stops. -/
def run {α β γ : Type} (f : α → Option β) : Calls α β γ → Option γ
  | .done result => some result
  | .call a next => (f a).bind fun b => run f (next b)

/-- The body calls `f` with `x`, in a run that comes there. -/
inductive Called {α β γ : Type} (f : α → Option β) : Calls α β γ → α → Prop where
  | here (a : α) (next : β → Calls α β γ) : Called f (.call a next) a
  | later (a : α) (next : β → Calls α β γ) (b : β) (x : α) :
      f a = some b → Called f (next b) x → Called f (.call a next) x

/-- **Asked where it is called.** The body ends well exactly where the function it is given
does for everything that the body calls it with. -/
theorem runs_iff_called {α β γ : Type} (f : α → Option β) (body : Calls α β γ) :
    (run f body).isSome ↔ ∀ x, Called f body x → (f x).isSome := by
  induction body with
  | done result =>
    refine ⟨fun _ x called => ?_, fun _ => rfl⟩
    cases called
  | call a next ih =>
    constructor
    · intro ends x called
      cases called with
      | here => cases h : f a with
        | none => simp [run, h] at ends
        | some b => rfl
      | later _ _ b _ gives inner =>
        refine (ih b).mp ?_ x inner
        simpa [run, gives] using ends
    · intro asked
      have first := asked a (.here a next)
      cases h : f a with
      | none => simp [h] at first
      | some b =>
        simpa [run, h] using (ih b).mpr fun x inner => asked x (.later a next b x h inner)

/-- **One that is kept** is right for anything of its types: then every body that may call
it, whenever it does, ends well. -/
theorem runs_of_any {α β γ : Type} (f : α → Option β) (any : ∀ x, (f x).isSome)
    (body : Calls α β γ) : (run f body).isSome :=
  (runs_iff_called f body).mpr fun x _ => any x

end Entia.Given
