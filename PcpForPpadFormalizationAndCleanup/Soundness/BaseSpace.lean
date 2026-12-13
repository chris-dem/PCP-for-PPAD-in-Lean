import PcpForPpadFormalizationAndCleanup.Soundness.Pipeline

/-! # The domain of the displacement estimate

The proof compares one repeated mean with its clipped image. No field estimate
away from the base cube, or at nonconstant replica vectors, is needed. -/

namespace PcpForPpad

noncomputable section

variable {I R : Type} [Fintype I] [Fintype R]

/-- Auxiliary. Four blocks of coordinates. -/
abbrev Base (ι : Type) [Fintype ι] := EuclideanSpace ℝ (Fin 4 × ι)

/-- Auxiliary. Storage with a replica index for every coordinate. -/
abbrev Rep (I R : Type) [Fintype I] [Fintype R] := EuclideanSpace ℝ (I × R)

/-- Paper: `def:base`.

[Final Version, Four-block cube, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
def inCube (x : EuclideanSpace ℝ I) : Prop := ∀ i, x i ∈ Set.Icc (-1 : ℝ) 2

/-- Paper: `def:base`.

[Final Version, Four-block cube, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
def repeatVector (R : Type) [Fintype R] (y : EuclideanSpace ℝ I) : Rep I R :=
  WithLp.toLp 2 fun p => y p.1

/-- Paper: `def:base`.

[Final Version, Four-block cube, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
def baseMean (x : Rep I R) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 fun i => (∑ r, x (i, r)) / Fintype.card R

lemma repeat_mem (y : EuclideanSpace ℝ I) : repeatVector R y ∈ replicaConst I R :=
  fun _ _ _ => rfl

lemma repeat_baseMean (x : Rep I R) : repeatVector R (baseMean x) = replicaMean x := rfl

lemma repeat_clip (y : EuclideanSpace ℝ I) (lo hi : ℝ) :
    repeatVector R (clipE lo hi y) = clipE lo hi (repeatVector R y) := rfl

/-- Paper: `lem:mean`.

[Final Version, Displacement at the mean, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
theorem baseMean_repeat [Nonempty R] (y : EuclideanSpace ℝ I) :
    baseMean (repeatVector R y) = y := by
  ext i
  have hc : (Fintype.card R : ℝ) ≠ 0 := by positivity
  simp [baseMean, repeatVector, hc]

/-- Paper: `lem:mean`.

[Final Version, Displacement at the mean, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
theorem baseMean_inCube [Nonempty R] {x : Rep I R} (hx : inCube x) : inCube (baseMean x) := by
  intro i
  have hc : (0 : ℝ) < Fintype.card R := by positivity
  change -1 ≤ (∑ r, x (i, r)) / Fintype.card R ∧ (∑ r, x (i, r)) / Fintype.card R ≤ 2
  constructor
  · rw [le_div_iff₀ hc, mul_comm]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => (hx (i, r)).1)
  · rw [div_le_iff₀ hc, mul_comm]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => (hx (i, r)).2)

/-- Paper: `def:base`.

[Final Version, Four-block cube, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
def liftField (v : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (x : Rep I R) : Rep I R :=
  repeatVector R (v (baseMean x))

variable {ι W : Type} [Fintype ι]

/-- Paper: `def:base`.

[Final Version, Four-block cube, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
def baseNorm (y : Base ι) : ℝ := Real.sqrt ((∑ i, y i ^ 2) / Fintype.card ι)

/-- Paper: `lem:mean`.

[Final Version, Displacement at the mean, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
theorem repNorm_repeat [Nonempty ι] [Nonempty R] (y : Base ι) :
    repNorm (repeatVector R y) = baseNorm y := by
  rw [repNorm, baseNorm, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin]
  simp only [repeatVector, WithLp.ofLp_toLp, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  have hr : (0 : ℝ) < Fintype.card R := by positivity
  have hi : (0 : ℝ) < Fintype.card ι := by positivity
  rw [← Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp
  ring

/-- Paper: `def:base`.

[Final Version, Four-block cube, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
def FarFromEndpoints (endpt : W → Prop) (point : W → Base ι) (τ : ℝ) (y : Base ι) : Prop :=
  ∀ w, endpt w → 10 * τ < baseNorm (y - point w)

/-- Paper: `lem:mean`.

[Final Version, Displacement at the mean, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
theorem endpoint_proximity_in_cube [Nonempty ι] [Nonempty R]
    (A : Rep (Fin 4 × ι) R →ₗ[ℝ] Rep (Fin 4 × ι) R)
    {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1)
    (hfix : ∀ y ∈ replicaConst (Fin 4 × ι) R, A y = y)
    (hgap : ∀ y, ‖A (y - replicaMean y)‖ ≤ (1 - κ) * ‖y - replicaMean y‖)
    (v : Base ι → Base ι) (far : Base ι → Prop) {β c : ℝ}
    (hd : ∀ y, inCube y → far y → c * β ≤ baseNorm (clipE (-1) 2 (y + β • v y) - y))
    (x : Rep (Fin 4 × ι) R) (hx : inCube x)
    (hr : far (baseMean x) →
      repNorm (x - clipE (-1) 2 (A x + β • repeatVector R (v (baseMean x)))) < β * c * κ) :
    ¬ far (baseMean x) := by
  intro hf
  have h := hd _ (baseMean_inCube hx) hf
  rw [← repNorm_repeat (R := R)] at h
  have he : liftField v (replicaMean x) = repeatVector R (v (baseMean x)) := by
    rw [← repeat_baseMean, liftField, baseMean_repeat]
  apply endpoint_proximity_at_mean A hk hk' hfix hgap (liftField v)
    (fun _ _ => repeat_mem _) x (β := β) (cstar := c)
  · rw [he]
    exact h
  · rw [he]
    exact hr hf

end
end PcpForPpad
