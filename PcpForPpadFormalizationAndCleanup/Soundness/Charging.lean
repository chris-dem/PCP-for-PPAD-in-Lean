import Mathlib

/-!
# Charging a few large errors in a root-mean-square bound

Used twice in the soundness argument (coarse synchronization and the fine
residual): most entries of an error vector are small, a small fraction may be
large (failed or unstable direct cones), and we want a root-mean-square bound.
-/

namespace PcpForPpad

/-- **Charging lemma, sum-of-squares form.** If all entries outside `S` have size at
most `a`, entries in `S` have size at most `B`, and `S` is at most a `θ` fraction of
the index set, then `∑ fᵢ² ≤ (a + B √θ)² · n`.

Paper: `lem:rms`.

[Lemma 6.2 (Charging in root mean square), p. 25](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=25) -/
theorem sum_sq_le_of_few_bad {ι : Type*} [Fintype ι] (f : ι → ℝ) (S : Finset ι)
    {a B θ : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hgood : ∀ i ∉ S, |f i| ≤ a) (hbad : ∀ i ∈ S, |f i| ≤ B)
    (hS : (S.card : ℝ) ≤ θ * Fintype.card ι) :
    ∑ i, f i ^ 2 ≤ (a + B * Real.sqrt θ) ^ 2 * Fintype.card ι := by
  classical
  have hterm : ∀ i, f i ^ 2 ≤ a ^ 2 + (if i ∈ S then B ^ 2 else 0) := by
    intro i
    by_cases hi : i ∈ S
    · have := hbad i hi
      simp only [hi, ite_true]
      have : f i ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      nlinarith [sq_nonneg a]
    · have := hgood i hi
      simp only [hi, ite_false, add_zero]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hsum : ∑ i, f i ^ 2 ≤ a ^ 2 * Fintype.card ι + S.card * B ^ 2 := by
    calc ∑ i, f i ^ 2 ≤ ∑ i, (a ^ 2 + (if i ∈ S then B ^ 2 else 0)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = a ^ 2 * Fintype.card ι + S.card * B ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
        simp [mul_comm]
  have hsq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hcross : 0 ≤ 2 * a * B * Real.sqrt θ * Fintype.card ι := by positivity
  calc ∑ i, f i ^ 2 ≤ a ^ 2 * Fintype.card ι + S.card * B ^ 2 := hsum
    _ ≤ a ^ 2 * Fintype.card ι + θ * Fintype.card ι * B ^ 2 := by
      gcongr
    _ ≤ (a + B * Real.sqrt θ) ^ 2 * Fintype.card ι := by
      have : (a + B * Real.sqrt θ) ^ 2 = a ^ 2 + 2 * a * B * Real.sqrt θ
          + B ^ 2 * Real.sqrt θ ^ 2 := by ring
      rw [this, hsq]
      nlinarith

/-- **Charging lemma, root-mean-square form.** Under the same hypotheses, on a
nonempty index set, `√(mean fᵢ²) ≤ a + B √θ`.

Paper: `lem:rms`.

[Lemma 6.2 (Charging in root mean square), p. 25](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=25) -/
theorem rms_le_of_few_bad {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (S : Finset ι)
    {a B θ : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hgood : ∀ i ∉ S, |f i| ≤ a) (hbad : ∀ i ∈ S, |f i| ≤ B)
    (hS : (S.card : ℝ) ≤ θ * Fintype.card ι) :
    Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) ≤ a + B * Real.sqrt θ := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := sum_sq_le_of_few_bad f S ha hB hθ hgood hbad hS
  have hpos : 0 ≤ a + B * Real.sqrt θ := by positivity
  rw [Real.sqrt_le_left hpos, div_le_iff₀ hn]
  exact h

end PcpForPpad
