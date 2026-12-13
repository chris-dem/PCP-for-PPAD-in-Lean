import Mathlib

/-!
# Rounding a point near a binary word

Final decoding step of the paper: if a real vector `x` is close to a binary word `e`
in mean square, then rounding `x` at `1/2` gives a word that differs from `e` in
few positions, because each wrong bit costs at least `1/4` in squared distance.
-/

namespace PcpForPpad

/-- Rounding at `1/2`.

Paper: `lem:round`.

[Lemma 6.8 (Rounding), p. 29](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=29) -/
noncomputable def roundHalf (t : ℝ) : Bool := decide (1 / 2 ≤ t)

/-- A bit as a real number.

Auxiliary. -/
def bitR (b : Bool) : ℝ := if b then 1 else 0

/-- Each wrongly rounded bit costs at least `1/4`. -/
lemma one_le_four_mul_sq_of_round_ne {t : ℝ} {b : Bool} (h : roundHalf t ≠ b) :
    1 ≤ 4 * (t - bitR b) ^ 2 := by
  cases b <;> simp_all [roundHalf, bitR] <;> nlinarith

/-- **Rounding lemma.** The number of positions where rounding `x` at `1/2` disagrees
with the binary word `e` is at most `4 ∑ⱼ (xⱼ - eⱼ)²`. Dividing by the block length:
if `x` is within normalized distance `r` of `e`, the rounded word is within relative
Hamming distance `4 r²` of `e`.

Paper: `lem:round`.

[Lemma 6.8 (Rounding), p. 29](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=29) -/
theorem card_round_ne_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (e : ι → Bool) :
    ((Finset.univ.filter fun j => roundHalf (x j) ≠ e j).card : ℝ) ≤
      4 * ∑ j, (x j - bitR (e j)) ^ 2 := by
  classical
  rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  calc ∑ j ∈ Finset.univ.filter (fun j => roundHalf (x j) ≠ e j), ((1 : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.univ.filter (fun j => roundHalf (x j) ≠ e j),
          4 * (x j - bitR (e j)) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.mem_filter] at hj
        simpa using one_le_four_mul_sq_of_round_ne hj.2
    _ ≤ ∑ j, 4 * (x j - bitR (e j)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => by positivity)

/-- Normalized form: relative Hamming distance `≤ 4 r²` when the mean squared
distance is `≤ r²`.

Paper: `lem:round`.

[Lemma 6.8 (Rounding), p. 29](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=29) -/
theorem rel_hamming_round_le {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ)
    (e : ι → Bool) {r : ℝ}
    (hr : (∑ j, (x j - bitR (e j)) ^ 2) / Fintype.card ι ≤ r ^ 2) :
    ((Finset.univ.filter fun j => roundHalf (x j) ≠ e j).card : ℝ) / Fintype.card ι
      ≤ 4 * r ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn]
  rw [div_le_iff₀ hn] at hr
  have := card_round_ne_le x e
  nlinarith

end PcpForPpad
