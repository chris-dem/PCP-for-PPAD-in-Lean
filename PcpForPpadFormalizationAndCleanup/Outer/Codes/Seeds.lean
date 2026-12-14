import PcpForPpadFormalizationAndCleanup.Outer.Codes.Windows

namespace PcpForPpad.Outer.Seeds
open Finset
open scoped BigOperators
noncomputable section

variable {I H : Type} [Fintype I] [DecidableEq I] [Group H] [Fintype H]
  (ρ : H →* Equiv.Perm I) (r : H)

/-- Auxiliary. -/
def count (y : Bits I) (x : Batch I) (b : ZMod 2) :=
  𝔼 g : H, ∑ i, hits b (dotBit y (shift ρ g (x i)))

/-- Auxiliary. -/
def penalty (k : ℕ) (y : Bits I) (x : Batch I) (b : ZMod 2) :=
  𝔼 g : H, score k b (window (ρ r) y k (ρ g) x)

omit [DecidableEq I] [Fintype H] in
lemma window_eq (k : ℕ) (y : Bits I) (x : Batch I) (g : H) (i : Fin 96) (j : Fin k) :
    window (ρ r) y k (ρ g) x (i,j) =
      dotBit y (shift ρ (r^j.val * g) (x i)) := by
  change (∑ a, y ((ρ r ^ j.val) a) * x i ((ρ g).symm a)) = _
  apply Fintype.sum_equiv (ρ (r ^ j.val))
  intro a
  simp [shift,← map_pow]

omit [DecidableEq I] in
lemma penalty_nonneg (k : ℕ) (y : Bits I) (x : Batch I) (b : ZMod 2) :
    0 ≤ penalty ρ r k y x b := expect_nonneg fun _ _ => score_pos ..

omit [DecidableEq I] in
lemma low_count {k : ℕ} (y : Bits I) (x : Batch I) (b : ZMod 2) (h : count ρ y x b ≤ 24) :
    1 ≤ penalty ρ r k y x b := by
  have he : (𝔼 g : H, ∑ p, hits b (window (ρ r) y k (ρ g) x p)) = k * count ρ y x b := by
    simp only [Fintype.sum_prod_type,window_eq]
    rw [expect_sum_comm]
    simp_rw [expect_sum_comm]
    have eq (i : Fin 96) (j : Fin k) :
        (𝔼 g, hits b (dotBit y (shift ρ (r^j.val * g) (x i)))) =
        𝔼 g, hits b (dotBit y (shift ρ g (x i))) :=
      Fintype.expect_equiv (Equiv.mulLeft (r^j.val)) _ _ (fun _ => rfl)
    simp_rw [eq]
    simp [count,← mul_sum,expect_sum_comm]
  apply le_trans _ (expect_le_expect (s := univ) (fun g _ =>
    score_lower k b (window (ρ r) y k (ρ g) x)))
  rw [expect_add_distrib,← expect_div,expect_sub_distrib,he,Fintype.expect_const,
    Fintype.expect_const]
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

lemma penalty_mean {k : ℕ} {y : Bits I} (h : width (ρ r) y k) (b : ZMod 2) :
    (𝔼 x, penalty ρ r k y x b) ≤ (1/128:ℝ)^k := by
  unfold penalty
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro g _
  rw [uniform_image _ (window_uniform _ _ h _)]
  exact score_bound _ (by simp) _

/-- Auxiliary. -/
def layer (k : ℕ) (x : Batch I) : ℝ := by
  classical
  exact ∑ y : {y : Bits I // width (ρ r) y k}, ∑ b, penalty ρ r k y.val x b

lemma layer_nonneg (k : ℕ) (x : Batch I) : 0 ≤ layer ρ r k x := by
  classical
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => penalty_nonneg ..

lemma layer_bound [Nonempty I] (hr : Transitive (ρ r)) (k : ℕ) :
    (𝔼 x, layer ρ r k x) ≤ 2*(1/32:ℝ)^k := by
  classical
  unfold layer
  simp_rw [expect_sum_comm]
  apply le_trans (sum_le_sum (fun y _ => sum_le_sum (fun b _ =>
    penalty_mean ρ r y.property b)))
  simp only [sum_const,card_univ,nsmul_eq_mul,ZMod.card,Nat.cast_ofNat]
  have hc := width_count (ρ r) hr k
  rw [Nat.card_eq_fintype_card] at hc
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (Fintype.card {y : Bits I // width (ρ r) y k} : ℝ) ≤ 4^k by exact_mod_cast hc)
    (by positivity))
  rw [mul_left_comm,← mul_pow]; norm_num

lemma single_layer {k : ℕ} (y : Bits I) (hw : width (ρ r) y k) (x : Batch I) (b : ZMod 2) :
    penalty ρ r k y x b ≤ layer ρ r k x := by
  classical
  let Y := {z : Bits I // width (ρ r) z k}
  let f := fun z : Y => ∑ a, penalty ρ r k z.val x a
  have hn : ∀ z ∈ univ, 0 ≤ f z := fun _ _ => sum_nonneg fun _ _ => penalty_nonneg ..
  have h : f ⟨y,hw⟩ ≤ ∑ z, f z := single_le_sum hn (mem_univ _)
  exact (single_le_sum (f := penalty ρ r k y x) (fun _ _ => penalty_nonneg ..)
    (mem_univ b)).trans h

/-- Paper: `lem:outer-seeds`.

[Final Version, Translation windows, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem seeds [Nonempty I] (hr : Transitive (ρ r)) :
    ∃ x : Batch I, ∀ y : Bits I, y ≠ 0 → ∀ b : ZMod 2, 24 < count ρ y x b := by
  classical
  let n := Fintype.card I
  have small : (𝔼 x, ∑ i ∈ range n, layer ρ r (i+1) x) < 1 := by
    rw [expect_sum_comm]
    apply lt_of_le_of_lt (sum_le_sum fun i _ => layer_bound ρ r hr (i+1))
    simp_rw [pow_succ]
    rw [← mul_sum,← sum_mul,geom_sum_eq (by norm_num : (1/32:ℝ) ≠ 1)]
    have hpos : 0 ≤ (1/32:ℝ)^n := by positivity
    generalize (1/32:ℝ)^n = z at *
    norm_num
    linarith
  obtain ⟨x,hx⟩ : ∃ x, (∑ i ∈ range n, layer ρ r (i+1) x) < 1 := by
    by_contra! h
    exact small.not_ge (le_expect univ_nonempty fun x _ => h x)
  refine ⟨x, fun y hy b => ?_⟩
  obtain ⟨k,hk,hkn,hw⟩ := width_exists (ρ r) y hy
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  by_contra! hb
  apply hx.not_ge
  apply (low_count ρ r (k := i+1) y x b hb).trans
  apply le_trans _ (single_le_sum (f := fun j => layer ρ r (j+1) x)
    (fun j _ => layer_nonneg ..) (mem_range.mpr (show i < n from hkn)))
  exact single_layer ρ r y hw x b

/-- Paper: `lem:outer-seeds`.

[Final Version, Translation windows, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem bias [Nonempty I] (hr : Transitive (ρ r)) :
    ∃ x : Batch I, ∀ y : Bits I, y ≠ 0 →
      |𝔼 g, 𝔼 i, walsh ℝ y (shift ρ g (x i))| ≤ 1/2 := by
  obtain ⟨x,hx⟩ := seeds ρ r hr
  refine ⟨x,fun y hy => ?_⟩
  have he (z : Bits I) : walsh ℝ y z = 2 * hits 0 (dotBit y z) - 1 ∧
      walsh ℝ y z = 1 - 2 * hits 1 (dotBit y z) := by
    unfold walsh
    generalize dotBit y z = b
    have hb : b = 0 ∨ b = 1 := by revert b; decide
    rcases hb with rfl|rfl <;> norm_num [hits,ZMod.val_one_eq_one_mod]
  have h0 := hx y hy 0
  have h1 := hx y hy 1
  unfold count at h0 h1
  rw [abs_le]
  constructor
  · simp_rw [fun z => (he z).1,expect_sub_distrib,← mul_expect,Fintype.expect_const]
    simp_rw [Fintype.expect_eq_sum_div_card (ι := Fin 96),Fintype.card_fin,← expect_div]
    norm_num
    linarith
  · simp_rw [fun z => (he z).2,expect_sub_distrib,← mul_expect,Fintype.expect_const]
    simp_rw [Fintype.expect_eq_sum_div_card (ι := Fin 96),Fintype.card_fin,← expect_div]
    norm_num
    linarith

end
end PcpForPpad.Outer.Seeds
