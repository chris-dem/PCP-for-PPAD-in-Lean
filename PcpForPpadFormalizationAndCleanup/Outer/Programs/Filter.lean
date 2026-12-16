import PcpForPpadFormalizationAndCleanup.Outer.Programs.Modes
import PcpForPpadFormalizationAndCleanup.Outer.Programs.Shared

namespace PcpForPpad.Outer.Program
open Finset
noncomputable section

variable {H I X Y : Type} [Group H] [Fintype I] [DecidableEq I]
  (ρ : H →* Equiv.Perm I) (K : Type) [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  (f : Gamma ρ → X)

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem mode_move (T : X →ₗ[K] Y) (e : Equiv.Perm (Gamma ρ)) (b : H)
    (he : ∀ k z, e (k * translateBy ρ z) = e k * translateBy ρ (shift ρ b z))
    (ν : Bits I) (k : Gamma ρ) :
    mode ρ K ν (fun l => T (f (e l))) k = T (mode ρ K (shift ρ b ν) f (e k)) := by
  rw [mode_pull,mode_pull,map_smul,map_sum]
  congr 1
  apply Fintype.sum_equiv (shift ρ b).toEquiv
  intro z
  simp [he,walsh_shift ρ,← shift_mul]

variable [Fintype H] (s : Finset (Bits I))

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem cutoff_move (T : X →ₗ[K] Y) (e : Equiv.Perm (Gamma ρ)) (b : H)
    (he : ∀ k z, e (k * translateBy ρ z) = e k * translateBy ρ (shift ρ b z)) (k : Gamma ρ) :
    cutoff ρ K (fun l => T (f (e l))) s k = T (cutoff ρ K f s (e k)) := by
  simp only [cutoff,Finset.sum_apply,block,Pi.smul_apply,map_sum,map_smul]
  apply sum_congr rfl
  intro v _
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft b)
  intro a
  simpa only [shift_mul,Equiv.coe_mulLeft] using mode_move ρ K f T e b he (shift ρ a v) k

/-- Auxiliary. -/
def filterMap : (Gamma ρ → X) →ₗ[K] (Gamma ρ → X) where
  toFun g := cutoff ρ K g s
  map_add' x y := by
    funext k
    simp [cutoff,block,mode,coeff,smul_add,sum_add_distrib]
  map_smul' t x := by
    funext k
    simp [cutoff,block,mode,coeff,smul_sum,smul_comm t]

variable {U D : Type} [Fintype D] (a : Bool) (g : D → Gamma ρ)

omit [Fintype H] [Fintype I] [DecidableEq I] [Fintype D] in
lemma move_shift (i : D) : ∃ b : H, ∀ k z, moves a g i (k * translateBy ρ z) =
    moves a g i k * translateBy ρ (shift ρ b z) := by
  cases a
  · refine ⟨(g i).right⁻¹,fun k z => ?_⟩
    change k * _ * g i = k * g i * _
    rw [mul_assoc,mul_assoc]
    congr 1
    apply (coords ρ).injective
    rw [right_move,right_move]
    simp [translateBy,coords,add_comm]
  · refine ⟨1,fun k z => ?_⟩
    rw [shift_one]
    exact (mul_assoc ..).symm

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem filter_line {T : D → (U → K) ≃ₗ[K] (U → K)} {C : Bool → LocalCode D K}
    {J : Set D} {x : Line (Gamma ρ) D U K} {y : Gamma ρ → U → K}
    (h : Certifies (moves a g) T C J x y) :
    Certifies (moves a g) T C J (fun b i => cutoff ρ K (x b i) s) (cutoff ρ K y s) := by
  refine ⟨?_,?_,fun i hi => by simp only [h.2.2 i hi]⟩
  · intro b k u r hr
    have hz : ∑ i, r i • x b i = 0 := by
      funext l j
      simpa using h.1 b l j r hr
    have hw := congrArg (filterMap ρ K s) hz
    rw [map_sum,map_zero] at hw
    simp only [map_smul] at hw
    simpa [filterMap] using congrFun (congrFun hw k) u
  · intro i k
    obtain ⟨b,hb⟩ := move_shift ρ a g i
    have hw := cutoff_move ρ K (x true i) s (T i).toLinearMap
      (moves a g i).symm b⁻¹ (by
        intro l z
        apply (moves a g i).injective
        simp [hb,← shift_mul]) (moves a g i k)
    have ht (l) : (T i).toLinearMap (x true i ((moves a g i).symm l)) = x false i l := by
      rw [LinearEquiv.coe_toLinearMap,← h.2.1,Equiv.apply_symm_apply]
    simpa only [ht,Equiv.symm_apply_apply] using! hw

end
end PcpForPpad.Outer.Program
