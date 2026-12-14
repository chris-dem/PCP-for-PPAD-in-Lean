import PcpForPpadFormalizationAndCleanup.Outer.Codes.Coordinates
import PcpForPpadFormalizationAndCleanup.Expanders.Mixing

namespace PcpForPpad.Outer
open Finset Walk
open scoped BigOperators
noncomputable section

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]

omit [Fintype I] [DecidableEq I] in
lemma twice (x : Bits I) : x+x = 0 := by
  funext i
  exact (show ∀ z : ZMod 2, z+z = 0 by decide) (x i)

omit [DecidableEq I] in
lemma walsh_symm (x y : Bits I) : walsh ℝ x y = walsh ℝ y x := by
  simp [walsh,dotBit,mul_comm]

lemma cancel_sum (x : Bits I) (h : x ≠ 0) : (∑ ν, walsh ℝ ν x) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hx : x i = 1 := by
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hi
  let e : Bits I := Pi.single i 1
  have he : walsh ℝ x e = -1 := by
    simp [walsh,dotBit,e,Pi.single_apply,hx,ZMod.val_one_eq_one_mod]
  have hs := Equiv.sum_comp (Equiv.addRight e) (walsh ℝ x)
  simp only [Equiv.coe_addRight,walsh_add,he,mul_neg_one,sum_neg_distrib] at hs
  simp_rw [fun ν => walsh_symm ν x]
  linarith

/-- Auxiliary. -/
def transform (f : Bits I → ℝ) (ν : Bits I) := ∑ x, walsh ℝ ν x * f x

/-- Paper: `lem:outer-walsh`.

[Final Version, Compression of a walk, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem orthogonal (x y : Bits I) :
    (∑ ν, walsh ℝ ν x * walsh ℝ ν y) = if x = y then (Fintype.card (Bits I) : ℝ) else (0:ℝ) := by
  simp_rw [← walsh_add]
  split
  · subst y
    rw [twice]; simp [walsh,dotBit]
  · rename_i h
    apply cancel_sum
    intro he
    exact h (add_right_cancel (he.trans (twice y).symm))

/-- Paper: `lem:outer-walsh`.

[Final Version, Compression of a walk, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem parseval (f : Bits I → ℝ) :
    (∑ ν, (transform f ν)^2) = Fintype.card (Bits I) * ‖vec f‖^2 := by
  have e (x : Bits I) : (∑ ν, walsh ℝ ν x * transform f ν) =
      Fintype.card (Bits I) * f x := by
    simp only [transform,Finset.mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← Finset.sum_mul,orthogonal]
    simp
  simp_rw [sq (transform f _)]
  conv_lhs =>
    arg 2; ext ν; lhs; unfold transform
  simp_rw [Finset.sum_mul,mul_right_comm (walsh ℝ _ _) (f _) (transform f _)]
  rw [sum_comm,Walk.norm_sq]
  simp_rw [← Finset.sum_mul,e,Finset.mul_sum,sq,mul_assoc]

/-- Auxiliary. -/
def translations (a : D → Bits I) : Walk (Bits I) D := fun d => Equiv.addRight (a d)


lemma character_step (a : D → Bits I) (f : Bits I → ℝ) (ν : Bits I) :
    transform ((translations a).avg f) ν = (𝔼 i, walsh ℝ ν (a i)) * transform f ν := by
  unfold transform avg
  simp_rw [mul_expect,expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight (a i))
  intro x
  have h : walsh ℝ ν (a i) * walsh ℝ ν (a i) = 1 := by
    rw [← walsh_add,twice]; simp [walsh,dotBit]
  simp only [translations,Equiv.coe_addRight,walsh_add]
  linear_combination -(walsh ℝ ν x * f (x+a i)) * h

/-- Paper: `lem:outer-walsh`.

[Final Version, Compression of a walk, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem translation_contraction (a : D → Bits I) {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ ν : Bits I, ν ≠ 0 → |𝔼 i, walsh ℝ ν (a i)| ≤ l) :
    (translations a).Contracts l := by
  intro f hf
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card (Bits I) : ℝ))
  rw [mul_left_comm _ (l^2),← parseval,← parseval,Finset.mul_sum]
  apply sum_le_sum
  intro ν _
  rw [character_step,mul_pow]
  by_cases hn : ν = 0
  · subst ν
    have hz : transform f 0 = 0 := by
      simpa [transform,walsh,dotBit] using (show (∑ x, f x) = 0 by
        rw [← Fintype.card_mul_expect,hf,mul_zero])
    simp [hz]
  have bound := pow_le_pow_left₀ (abs_nonneg _) (h _ hn) 2
  rw [sq_abs] at bound
  exact mul_le_mul_of_nonneg_right bound (sq_nonneg _)

end
end PcpForPpad.Outer
