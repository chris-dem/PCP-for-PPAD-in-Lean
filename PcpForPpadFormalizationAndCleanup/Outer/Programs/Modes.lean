import PcpForPpadFormalizationAndCleanup.Outer.Programs.Queries
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Orbit
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Walsh

namespace PcpForPpad.Outer.Program
open Finset
noncomputable section

variable {H I X : Type} [Group H] [Fintype I] [DecidableEq I]
  (ρ : H →* Equiv.Perm I) (K : Type) [Field K] [AddCommGroup X] [Module K X]
  (ν : Bits I) (f : Gamma ρ → X)

local notation "M" => (Fintype.card (Bits I) : K)

/-- Auxiliary. -/
def coeff (u : H) : X :=
  M⁻¹ • ∑ z, walsh K ν z • f ((coords ρ).symm (z,u))

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
def mode (k : Gamma ρ) : X :=
  walsh K ν (coords ρ k).1 • coeff ρ K ν f k.right

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem bits_invertible (h : (2:K) ≠ 0) : (Fintype.card (Bits I) : K) ≠ 0 := by
  simp [Bits,ZMod.card,h]

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem mode_pull (k : Gamma ρ) :
    mode ρ K ν f k = M⁻¹ • ∑ z, walsh K ν z • f (k * translateBy ρ z) := by
  rw [mode,coeff,smul_comm,smul_sum]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.addLeft (coords ρ k).1)
  intro z
  have he : k * translateBy ρ z =
      (coords ρ).symm ((coords ρ k).1 + z,k.right) := by
    apply (coords ρ).injective
    simp [right_move,translateBy]
  rw [he,← mul_smul,Equiv.coe_addLeft,← walsh_add,← add_assoc,twice,zero_add]

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem mode_sum (h : (2:K) ≠ 0) : ∑ v, mode ρ K v f = f := by
  have cancel (x : Bits I) (hx : x ≠ 0) : (∑ v, walsh K v x) = 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have hu : x i = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hi
    let e : Bits I := Pi.single i 1
    have he : walsh K x e = -1 := by
      simp [walsh,dotBit,e,Pi.single_apply,hu,ZMod.val_one_eq_one_mod]
    have hs := Equiv.sum_comp (Equiv.addRight e) (walsh K x)
    simp only [Equiv.coe_addRight,walsh_add,he,mul_neg_one,sum_neg_distrib] at hs
    have hc (v : Bits I) : walsh K v x = walsh K x v := by simp [walsh,dotBit,mul_comm]
    simp_rw [hc]
    apply (mul_eq_zero.mp (show (2:K) * ∑ v, walsh K x v = 0 by
      rw [two_mul,← neg_eq_iff_add_eq_zero]; exact hs)).resolve_left h
  funext k
  rw [Finset.sum_apply]
  simp_rw [mode_pull]
  rw [← smul_sum]
  rw [sum_comm]
  simp_rw [← sum_smul]
  rw [sum_eq_single (0 : Bits I)]
  · have he : (∑ v : Bits I, walsh K v 0) = M := by simp [walsh,dotBit]
    rw [he,inv_smul_smul₀ (bits_invertible (I := I) K h)]
    have ht : translateBy ρ 0 = 1 := rfl
    rw [ht,mul_one]
  · intro z _ hz
    rw [cancel z hz,zero_smul]
  · simp

variable [Fintype H]
local notation "B" => (Fintype.card H : K)

/-- Each group element is counted, including stabilizers.
Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
def block : Gamma ρ → X := B⁻¹ • ∑ a, mode ρ K (shift ρ a ν) f

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem in_orbit : block ρ K ν f ∈ frequencySpace ρ K ν X := by
  apply Submodule.smul_mem
  refine ⟨fun a => coeff ρ K (shift ρ a ν) f,?_⟩
  funext k
  simp [synthesis,mode]

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
def cutoff (s : Finset (Bits I)) : Gamma ρ → X := ∑ v ∈ s, block ρ K v f

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem cutoff_step (s : Finset (Bits I)) (hn : ν ∉ s) :
    cutoff ρ K f (insert ν s) - cutoff ρ K f s ∈ frequencySpace ρ K ν X := by
  simpa [cutoff,sum_insert hn] using in_orbit ρ K ν f

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem cutoff_all (h : (2:K) ≠ 0) (hb : B ≠ 0) :
    cutoff ρ K f univ = f := by
  unfold cutoff block
  rw [← smul_sum,sum_comm]
  have hs (a : H) : ∑ v, mode ρ K (shift ρ a v) f = f :=
    (Equiv.sum_comp (shift ρ a).toEquiv (fun v => mode ρ K v f)).trans (mode_sum ρ K f h)
  simp_rw [hs]
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ hb]

end
end PcpForPpad.Outer.Program
