import PcpForPpadFormalizationAndCleanup.Interfaces.Contracts
import PcpForPpadFormalizationAndCleanup.Expanders.Averaging

/-! Block geometry in the very space used by the decoder. -/
namespace PcpForPpad
namespace Geo
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι]

/-- Auxiliary. All four blocks use the same divisor. -/
def dot (x y : Base ι) := ⟪x,y⟫ / (Fintype.card ι : ℝ)

/-- Auxiliary. -/
def block (x : Base ι) (b : Fin 4) (j : ι) := x (b,j)

/-- Auxiliary. -/
def ms (f : ι → ℝ) := 𝔼 i, f i ^ 2

/-- Auxiliary. -/
def bits (w : ι → Bool) (i : ι) := bitR (w i)

lemma norm_scale (x : Base ι) : baseNorm x = ‖x‖ / Real.sqrt (Fintype.card ι) := by
  rw [baseNorm, norm_eq_sqrt_sum, Real.sqrt_div' _ (by positivity)]

lemma nn (x : Base ι) : 0 ≤ baseNorm x := Real.sqrt_nonneg _

lemma sq_norm (x : Base ι) : baseNorm x ^ 2 = (∑ i, x i ^ 2) / Fintype.card ι :=
  Real.sq_sqrt (by positivity)

lemma triangle (x y z : Base ι) : baseNorm (x-z) ≤ baseNorm (x-y) + baseNorm (y-z) := by
  simp only [norm_scale, ← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub x y z) (by positivity)

lemma swap (x y : Base ι) : baseNorm (x-y) = baseNorm (y-x) := by
  rw [norm_scale, norm_scale, norm_sub_rev]

lemma scale (c : ℝ) (x : Base ι) : baseNorm (c • x) = |c| * baseNorm x := by
  rw [norm_scale, norm_scale, norm_smul, Real.norm_eq_abs, mul_div_assoc]

lemma norm_add (x y : Base ι) : baseNorm (x+y) ≤ baseNorm x + baseNorm y := by
  simp only [norm_scale, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)

lemma dot_self (x : Base ι) : dot x x = baseNorm x ^ 2 := by
  rw [dot, real_inner_self_eq_norm_sq, sq_norm, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

lemma dot_comm (x y : Base ι) : dot x y = dot y x := by rw [dot, dot, real_inner_comm]

lemma dot_add (x y z : Base ι) : dot (x+y) z = dot x z + dot y z := by
  simp only [dot, inner_add_left, add_div]

lemma dot_sub (x y z : Base ι) : dot (x-y) z = dot x z - dot y z := by
  simp only [dot, inner_sub_left, sub_div]

lemma dot_scale (c : ℝ) (x y : Base ι) : dot (c • x) y = c * dot x y := by
  simp only [dot, real_inner_smul_left, mul_div_assoc]

lemma dot_le (x y : Base ι) : |dot x y| ≤ baseNorm x * baseNorm y := by
  rw [dot, abs_div, abs_of_nonneg (show (0:ℝ) ≤ Fintype.card ι by positivity), norm_scale, norm_scale,
    div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_real_inner_le_norm x y) (by positivity)

lemma sq_add (x y : Base ι) :
    baseNorm (x+y)^2 = baseNorm x ^ 2 + 2 * dot x y + baseNorm y ^ 2 := by
  rw [← dot_self, dot_add, dot_comm x, dot_add, dot_comm y (x+y), dot_add,
    dot_comm y x, dot_self, dot_self]
  ring

lemma sq_sub (x y : Base ι) :
    baseNorm (x-y)^2 = baseNorm x ^ 2 - 2 * dot x y + baseNorm y ^ 2 := by
  simp only [← dot_self, dot, inner_sub_left, inner_sub_right, real_inner_comm y x]
  ring

lemma norm_mono {x y : Base ι} (h : ∀ i, |x i| ≤ |y i|) : baseNorm x ≤ baseNorm y := by
  apply le_of_sq_le_sq _ (nn _)
  rw [sq_norm, sq_norm]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => sq_le_sq.mpr (h i)) (by positivity)

/-- Paper: `lem:blockmetric`.

[Final Version, Block distances, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
theorem sum_blocks (x : Base ι) : baseNorm x ^ 2 = ∑ b, ms (block x b) := by
  simp only [sq_norm, Fintype.sum_prod_type, ms, block, Fintype.expect_eq_sum_div_card, sum_div]

lemma ms_le (x : Base ι) (b : Fin 4) : ms (block x b) ≤ baseNorm x ^ 2 := by
  rw [sum_blocks]
  exact single_le_sum (f := fun i => ms (block x i))
    (fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) (mem_univ b)

lemma only_block {x : Base ι} {b : Fin 4} (h : ∀ i : Fin 4 × ι, i.1 ≠ b → x i = 0) :
    baseNorm x ^ 2 = ms (block x b) := by
  rw [sum_blocks, sum_eq_single b]
  · intro j _ hj
    simp [ms, block, fun k => h (j,k) hj]
  · simp

lemma continuous_base : Continuous (baseNorm (ι := ι)) := by
  simp_rw [funext (norm_scale (ι := ι))]
  fun_prop

variable [Nonempty ι]

lemma norm_zero_iff (x : Base ι) : baseNorm x = 0 ↔ x = 0 := by
  rw [norm_scale, div_eq_zero_iff, norm_eq_zero]
  simp [show Real.sqrt (Fintype.card ι) ≠ 0 by positivity]

lemma ms_bits (u v : ι → Bool) :
    ms (bits u - bits v) = relDist u v := by
  rw [ms, Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity), relDist_mul_card]
  apply sum_congr rfl
  intro i _
  cases hu : u i <;> cases hv : v i <;> norm_num [bits, bitR, hu, hv]

/-- Auxiliary. -/
def mix (t a b : ℝ) := (1-t)*a+t*b

omit [Nonempty ι] in
/-- Paper: `lem:blockmetric`.

[Final Version, Block distances, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
theorem binary_chord (a b c : ι → Bool) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    min t (1-t) ^ 2 * relDist a b ≤
      ms (fun i => mix t (bits a i) (bits b i) - bits c i) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [ms, relDist]
  | inr h =>
    rw [← ms_bits, ms, ms, mul_expect]
    apply expect_le_expect
    intro i _
    rw [← mul_pow, sq_le_sq, abs_mul, abs_of_nonneg (le_min ht.1 (sub_nonneg.mpr ht.2))]
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;>
      norm_num [bits, bitR, ha, hb, hc, mix] <;> grind [abs_eq_max_neg]

/-- Threshold errors cost at least $(2/5)^2$ each.
Paper: `lem:blockmetric`.

[Final Version, Block distances, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
theorem seed_error (f : ι → ℝ) (w : ι → Bool) {ξ : ℝ} (h : ξ ∈ Set.Icc (2/5:ℝ) (3/5)) :
    (2/5:ℝ)^2 * relDist (fun i => decide (ξ ≤ f i)) w ≤ ms (f - bits w) := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card ι by positivity)
  rw [mul_assoc, relDist_mul_card, Finset.mul_sum, ms, Fintype.expect_eq_sum_div_card,
    div_mul_cancel₀ _ (by positivity)]
  apply sum_le_sum
  intro i _
  split
  · rename_i he
    rw [mul_one, sq_le_sq, abs_of_pos (by norm_num : (0:ℝ) < 2/5)]
    cases hw : w i <;> simp [hw,bits,bitR] at he ⊢ <;> grind [abs_eq_max_neg]
  · rw [mul_zero]; exact sq_nonneg _

end
end Geo
end PcpForPpad
