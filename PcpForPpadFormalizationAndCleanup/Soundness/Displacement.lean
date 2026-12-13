import PcpForPpadFormalizationAndCleanup.Soundness.BaseSpace
import PcpForPpadFormalizationAndCleanup.Soundness.RationalBudgets

namespace PcpForPpad

noncomputable section

variable {ι W R : Type} [Fintype ι] [Fintype R]

/-- Auxiliary. Relative Hamming distance, used for symbols as well as bits. -/
def relDist {α : Type} [DecidableEq α] (u v : ι → α) : ℝ :=
  ((Finset.univ.filter fun i => u i ≠ v i).card : ℝ) / Fintype.card ι

/-- Auxiliary. Only the first block is decoded. -/
def rounded (x : Base ι) : ι → Bool := fun i => roundHalf (x (0, i))

/-- The gap and fixed subspace of the actual mixing operator.
Paper: `def:mix`.

[Final Version, Mixing operator, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
structure Mixing (A : Rep (Fin 4 × ι) R →ₗ[ℝ] Rep (Fin 4 × ι) R) (κ : ℝ) : Prop where
  fixed : ∀ y ∈ replicaConst (Fin 4 × ι) R, A y = y
  gap : ∀ y, ‖A (y - replicaMean y)‖ ≤ (1 - κ) * ‖y - replicaMean y‖

/-- Paper: `cor:cube`.

[Final Version, In-cube decoding, p. 7](../../paper/PCP-for-PPAD-final.pdf#page=7) -/
theorem decoding_core_in_cube [Nonempty ι] [Nonempty R]
    {A : Rep (Fin 4 × ι) R →ₗ[ℝ] Rep (Fin 4 × ι) R} {κ : ℝ}
    (hk : 0 < κ) (hk' : κ ≤ 1) (hm : Mixing A κ)
    (endpt : W → Prop) (point : W → Base ι) (word : W → ι → Bool)
    (hw : ∀ w, endpt w → ∀ j, point w (0, j) = bitR (word w j))
    (v : Base ι → Base ι) {β c τ : ℝ}
    (hd : ∀ y, inCube y → FarFromEndpoints endpt point τ y →
      c * β ≤ baseNorm (clipE (-1) 2 (y + β • v y) - y))
    (x : Rep (Fin 4 × ι) R) (hx : inCube x)
    (hr : FarFromEndpoints endpt point τ (baseMean x) →
      repNorm (x - clipE (-1) 2 (A x + β • repeatVector R (v (baseMean x)))) < β * c * κ) :
    ∃ w, endpt w ∧ relDist (rounded (baseMean x)) (word w) ≤ 4 * (10 * τ) ^ 2 := by
  have hn := endpoint_proximity_in_cube A hk hk' hm.fixed hm.gap v _ hd x hx hr
  unfold FarFromEndpoints at hn
  push Not at hn
  obtain ⟨w, he, hc⟩ := hn
  refine ⟨w, he, rel_hamming_round_le (fun j => baseMean x (0, j)) (word w) ?_⟩
  let z := baseMean x - point w
  have hl : baseNorm z ^ 2 ≤ (10 * τ) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
  rw [baseNorm, Real.sq_sqrt (by positivity), Fintype.sum_prod_type] at hl
  apply le_trans _ hl
  apply div_le_div_of_nonneg_right _ (by positivity)
  have heq : ∀ j, baseMean x (0, j) - bitR (word w j) = z (0, j) := by
    intro j; simp [z, hw w he]
  simp_rw [heq]
  exact Finset.single_le_sum (f := fun b => ∑ j, z (b, j) ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ _)

/-- The three local estimates to be supplied by the circuit layout. Estimator
accuracy is separate, so the logical and physical implementations can differ.
Paper: `def:cones`.

[Final Version, Local error contract, p. 6](../../paper/PCP-for-PPAD-final.pdf#page=6) -/
structure ConeBounds [DecidableEq ι] [DecidableEq R] (p : BudgetInputs) (b : RationalBudgets)
    (f est target : Rep (Fin 4 × ι) R) (failed unstable : Finset ((Fin 4 × ι) × R)) : Prop where
  pointwise : ∀ i, |f i| ≤ p.ar * b.ε + b.β * |est i - target i| +
    (if i ∈ unstable then 3 * b.β * p.B else 0) + (if i ∈ failed then 3 else 0)
  few_unstable : (unstable.card : ℝ) ≤ p.unstable * Fintype.card ((Fin 4 × ι) × R)
  few_failed : (failed.card : ℝ) ≤ p.total * b.δ * Fintype.card ((Fin 4 × ι) × R)

/-- Paper: `cor:cube`.

[Final Version, In-cube decoding, p. 7](../../paper/PCP-for-PPAD-final.pdf#page=7) -/
theorem decoding_of_cone_bounds_in_cube [Nonempty ι] [Nonempty R] [DecidableEq ι] [DecidableEq R]
    {A : Rep (Fin 4 × ι) R →ₗ[ℝ] Rep (Fin 4 × ι) R} {p : BudgetInputs} {b : RationalBudgets}
    (hb : BudgetConditions p b) (hm : Mixing A p.κ)
    (endpt : W → Prop) (point : W → Base ι) (word : W → ι → Bool)
    (hw : ∀ w, endpt w → ∀ j, point w (0, j) = bitR (word w j))
    (v : Base ι → Base ι) {τ : ℝ}
    (hd : ∀ y, inCube y → FarFromEndpoints endpt point τ y →
      p.c * b.β ≤ baseNorm (clipE (-1) 2 (y + (b.β : ℝ) • v y) - y))
    (x : Rep (Fin 4 × ι) R) (hx : inCube x) (est : Rep (Fin 4 × ι) R)
    (hest : FarFromEndpoints endpt point τ (baseMean x) →
      repNorm (est - repeatVector R (v (baseMean x))) < p.c * p.κ / 100)
    (hc : FarFromEndpoints endpt point τ (baseMean x) →
      ∃ failed unstable, ConeBounds p b
        (x - clipE (-1) 2 (A x + (b.β : ℝ) • repeatVector R (v (baseMean x))))
        est (repeatVector R (v (baseMean x))) failed unstable) :
    ∃ w, endpt w ∧ relDist (rounded (baseMean x)) (word w) ≤ 4 * (10 * τ) ^ 2 := by
  refine decoding_core_in_cube p.gap_pos p.gap_le hm endpt point word hw v hd x hx ?_
  intro hfar
  obtain ⟨failed, unstable, H⟩ := hc hfar
  have he : (0 : ℝ) < b.ε := by exact_mod_cast hb.eps_pos
  have hd' : (0 : ℝ) < b.δ := by exact_mod_cast hb.delta_pos
  have hb' : (0 : ℝ) < b.β := by exact_mod_cast hb.beta_pos
  have hf := fine_residual_bound _ _ _ failed unstable p.ar_nonneg he.le hb' p.bound_nonneg
    p.unstable_pos.le (mul_nonneg p.total_nonneg hd'.le) H.pointwise H.few_unstable H.few_failed
    (hest hfar) p.small hb.fine
  exact hf.trans (half_lt_self (mul_pos (mul_pos hb' p.displacement_pos) p.gap_pos))

end
end PcpForPpad
