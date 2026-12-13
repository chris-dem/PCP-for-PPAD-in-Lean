import Mathlib
import Cslib.Foundations.Data.Polynomial.Monotone
import Cslib.Algorithms.Lean.TimeM

/-!
# Polynomial cost

Parts (iii) and (iv) of the main theorem say that the reduction `R` and the decoder `D`
run in polynomial time. In this library both are Lean functions in cslib's cost monad
`TimeM ℕ`. A computation `TimeM ℕ α` is a value together with a cost (`time`), and
`bind` adds costs.

**The cost model.** One unit is one bit operation: reading or writing one bit, or
one step of schoolbook arithmetic on one bit of a binary numeral. Emitting a gate or
a bit of output costs its encoding length. Pure bookkeeping (pattern matching,
variable lookup) is free.

**Trust.** cslib does not check the `time` fields against the code: a computation's
cost is whatever its `tick`s say. So a cost bound is a statement about the annotated
program and must be read together with it. The main theorem is therefore stated for
one explicit reduction (see `Main.lean`), never "there exists a reduction with
polynomial cost", which would be trivially true. Linking the annotations to cslib's
Turing machines (`Cslib.Turing.SingleTapeTM.PolyTimeComputable`) would remove this
trust; this is required for milestone M3 in ROADMAP.md.
-/

namespace PcpForPpad

open Cslib.Algorithms.Lean

universe u

/-- `f` costs at most a polynomial in the size of its input.

Auxiliary. -/
def PolyCost {α β : Type*} (f : α → TimeM ℕ β) (size : α → ℕ) : Prop :=
  ∃ q : Polynomial ℕ, ∀ a, (f a).time ≤ q.eval (size a)

/-- The output of `f` has size at most a polynomial in the size of its input.

Auxiliary. -/
def PolySize {α β : Type*} (f : α → β) (sa : α → ℕ) (sb : β → ℕ) : Prop :=
  ∃ q : Polynomial ℕ, ∀ a, sb (f a) ≤ q.eval (sa a)

/-- A pure computation costs nothing.

Paper: `lem:poly`.

[Final Version, Polynomial composition, p. 9](../paper/PCP-for-PPAD-final.pdf#page=9) -/
lemma PolyCost.pure {α β : Type*} (g : α → β) (size : α → ℕ) :
    PolyCost (fun a => (Pure.pure (g a) : TimeM ℕ β)) size :=
  ⟨0, fun a => by simp⟩

/-- Weakening the size measure.

Paper: `lem:poly`.

[Final Version, Polynomial composition, p. 9](../paper/PCP-for-PPAD-final.pdf#page=9) -/
lemma PolyCost.mono {α β : Type*} {f : α → TimeM ℕ β} {s s' : α → ℕ}
    (hf : PolyCost f s) (hs : ∀ a, s a ≤ s' a) : PolyCost f s' := by
  obtain ⟨q, hq⟩ := hf
  exact ⟨q, fun a => (hq a).trans (Polynomial.eval_mono q (hs a))⟩

/-- Sequential composition: if `f` has polynomial cost and polynomial output size, and
the continuation `g` has polynomial cost in the sizes of the input and of `f`'s output,
then `f >>= g a` has polynomial cost.

Paper: `lem:poly`.

[Final Version, Polynomial composition, p. 9](../paper/PCP-for-PPAD-final.pdf#page=9) -/
lemma PolyCost.bind {α : Type*} {β γ : Type u} {f : α → TimeM ℕ β} {g : α → β → TimeM ℕ γ}
    {sa : α → ℕ} {sb : β → ℕ} (hf : PolyCost f sa) (hs : PolySize (fun a => (f a).ret) sa sb)
    (hg : PolyCost (fun ab : α × β => g ab.1 ab.2) (fun ab => sa ab.1 + sb ab.2)) :
    PolyCost (fun a => f a >>= g a) sa := by
  obtain ⟨qf, hqf⟩ := hf
  obtain ⟨qs, hqs⟩ := hs
  obtain ⟨qg, hqg⟩ := hg
  refine ⟨qf + qg.comp (Polynomial.X + qs), fun a => ?_⟩
  have h1 := hqf a
  have h2 := hqg (a, (f a).ret)
  dsimp only at h2
  have h3 : sa a + sb (f a).ret ≤ sa a + qs.eval (sa a) := Nat.add_le_add_left (hqs a) _
  have h4 := Polynomial.eval_mono qg h3
  simp only [TimeM.time_bind, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X]
  omega

end PcpForPpad
