import PcpForPpadFormalizationAndCleanup.Outer.Representation.Tower
import PcpForPpadFormalizationAndCleanup.Outer.Programs.Rows
import PcpForPpadFormalizationAndCleanup.Outer.Programs.Gates

namespace PcpForPpad.Outer.Evolution
open Program Finset Polynomial
noncomputable section

/-- Auxiliary. -/
abbrev Tape (K : Type) := Macro.Axis → ℕ → K

variable {K A T Y : Type} [Field K] [DecidableEq A] [AddCommGroup Y]
  {ℓ d : ℕ} (ω : K) (r : Macro.Record)

/-- Auxiliary. -/
def oppositeEdit (σ : Macro.Alphabet) : Macro.Alphabet :=
  fun i => (σ i).map Bool.not

/-- Paper: `lem:preparation`.

[Final Version, Local evolution, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem inverse_vector (σ : Macro.Alphabet) :
    r.vector (K := K) (oppositeEdit σ) = -r.vector σ := by
  funext i j
  simp only [Macro.Record.vector,oppositeEdit,Pi.neg_apply]
  cases σ i with
  | none => simp [Macro.coeff]
  | some b => cases b <;> simp [Macro.coeff] <;> split_ifs <;> simp

/-- Auxiliary. -/
def routed (a : Macro.Axis) (π : Equiv.Perm (Address ℓ)) (b : Tape K) :=
  interpolate ℓ ω (fun x => b a (val (π x)))

/-- Paper: `lem:preparation`.

[Final Version, Local evolution, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem routed_add (a : Macro.Axis) (π : Equiv.Perm (Address ℓ)) (b u : Tape K) :
    routed ω a π (b+u) = routed ω a π b + routed ω a π u := by
  simp [routed,interpolate,add_mul,sum_add_distrib]

/-- Every routed variable occurrence changes by one specified Lagrange term.
Paper: `lem:preparation`.

[Final Version, Local evolution, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem singleton_change (a : Macro.Axis) (π : Equiv.Perm (Address ℓ))
    (σ : Macro.Alphabet) (b : Tape K) (hj : r.dest.2 < 2^ℓ) :
    let j := if a.1 = r.dest.1 then r.dest.2 else 0
    let i := π.symm (digit.symm ⟨j,by unfold j; split <;> first | assumption | positivity⟩)
    routed ω a π (b + r.vector σ) - routed ω a π b =
      C (Macro.coeff (σ a)) * lagrange ℓ ω (val i) := by
  intro j i
  rw [routed_add,add_sub_cancel_left,routed,interpolate,sum_eq_single i]
  · have he : val (π i) = j := by simp [i,Program.val]
    simp only [Macro.Record.vector,he,j,ite_true]
  · intro x _ hx
    have hn : val (π x) ≠ j := by
      intro he
      apply hx
      unfold i
      rw [Equiv.eq_symm_apply,Equiv.eq_symm_apply]
      exact Fin.ext he
    simp [Macro.Record.vector,show val (π x) ≠ (if a.1 = r.dest.1 then r.dest.2 else 0) from hn]
  · simp

/-- Auxiliary. -/
def primary (a : T → A → Macro.Axis) (π : T → A → Equiv.Perm (Address ℓ)) (S : T → Finset A)
    (b : Tape K) (t : T) := ∏ j ∈ S t, routed ω (a t j) (π t j) b

/-- All additive postprocessing, including the tuple of intermediate encodings,
commutes with logical increments.
Paper: `lem:preparation`.

[Final Version, Local evolution, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem top (a : T → A → Macro.Axis) (π : T → A → Equiv.Perm (Address ℓ)) (S : T → Finset A)
    (hs : ∀ t, (S t).card ≤ d) (L : (T → K[X]) →+ Y) (b : Macro.Body) (w : Bool) :
    let p := L ∘ primary ω a π S
    let x := Tower.prepare (r.vector (K := K)) d p (Macro.embed b)
    let y := Tower.prepare (r.vector (K := K)) d p (Macro.embed (r.apply b w))
    let σ := r.symbol b w
    Tower.update σ x = y ∧ Tower.update (oppositeEdit σ) y = x := by
  intro p x y σ
  have hp : Degree d p := by
    apply Degree.map
    exact tuple (fun t b => primary ω a π S b t) fun t =>
      occurrence_degree _ _ (fun j => routed_add ω (a t j) (π t j)) (S t) (hs t)
  have he : Tower.update σ x = y := by
    unfold x y σ
    rw [Tower.update_prepare _ hp,Macro.additive]
  exact ⟨he,by rw [← he]; exact Tower.reverse_prepare _ hp _ _ (inverse_vector r σ) _⟩

end
end PcpForPpad.Outer.Evolution
