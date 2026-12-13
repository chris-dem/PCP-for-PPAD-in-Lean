import PcpForPpadFormalizationAndCleanup.Soundness.Chain

/-!
# The soundness chain, joined

`fine_residual_bound` (Lemma 6.6), `endpoint_proximity_concrete` (Theorem 6.7) and
`decoding_core` (Corollary 6.9) are separate theorems in `Chain.lean`, each taking the
previous one's conclusion as a hypothesis. Here they are composed into one theorem.
What remains as a hypothesis is what the paper derives from the gate-level circuit:
the entrywise bound on the residual, with its unstable and failed sets and their
densities, and the accuracy of the field estimator (ingredient (B)).
-/

namespace PcpForPpad

variable {ι R : Type*} [Fintype ι] [Fintype R]

/-- **Decoding from the cone bounds.** Lemma 6.6, Theorem 6.7 and Corollary 6.9,
composed. Assume the hypotheses of Corollary 6.9 on the replica map `A`, the field `v`
and the desired endpoints, and the two budgets of Section 6. Assume also that whenever
the replica mean `X̄` is far from every endpoint, the residual
`X - clip(A X + β v(X̄))` obeys the entrywise bound of the proof of Lemma 6.6, for some
estimator output `w` with `‖w - v(X̄)‖_rep < c_* κ/100` and unstable and failed sets of
densities at most `q₀` and `θ`. Then rounding the first block of `X̄` at `1/2` gives a
word within relative Hamming distance `4(10τ)²` of an endpoint's word.

Paper: `cor:decoding-core`.

[Corollary 6.9 (Decoding core), p. 29](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=29) -/
theorem decoding_of_cone_bounds [Nonempty ι] [Nonempty R] [DecidableEq ι] [DecidableEq R]
    (A : EuclideanSpace ℝ ((Fin 4 × ι) × R) →ₗ[ℝ] EuclideanSpace ℝ ((Fin 4 × ι) × R))
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hAK : ∀ y ∈ replicaConst (Fin 4 × ι) R, A y = y)
    (hgap : ∀ y, ‖A (y - replicaMean y)‖ ≤ (1 - κ) * ‖y - replicaMean y‖)
    (v : EuclideanSpace ℝ ((Fin 4 × ι) × R) → EuclideanSpace ℝ ((Fin 4 × ι) × R))
    (hvK : ∀ y ∈ replicaConst (Fin 4 × ι) R, v y ∈ replicaConst (Fin 4 × ι) R)
    {β cstar τ Car ε B₁ q₀ θ : ℝ}
    (ends : Finset (EuclideanSpace ℝ ((Fin 4 × ι) × R)))
    (word : EuclideanSpace ℝ ((Fin 4 × ι) × R) → ι → Bool)
    (hendsK : ∀ P ∈ ends, P ∈ replicaConst (Fin 4 × ι) R)
    (hword : ∀ P ∈ ends, ∀ j r, P ((0, j), r) = bitR (word P j))
    (hdisp : ∀ Y, (∀ P ∈ ends, 10 * τ < repNorm (Y - P)) →
      cstar * β ≤ repNorm (clipE (-1) 2 (Y + β • v Y) - Y))
    (hCar : 0 ≤ Car) (hε : 0 ≤ ε) (hβ : 0 < β) (hB : 0 ≤ B₁) (hq : 0 ≤ q₀) (hθ : 0 ≤ θ)
    (hq₀ : 20 * (B₁ + 1) * Real.sqrt q₀ < cstar * κ / 20)
    (hfine : 2 * Car * ε + 6 * Real.sqrt θ < β * cstar * κ / 20)
    (X : EuclideanSpace ℝ ((Fin 4 × ι) × R))
    (hcones : (∀ P ∈ ends, 10 * τ < repNorm (replicaMean X - P)) →
      ∃ (w : EuclideanSpace ℝ ((Fin 4 × ι) × R)) (failed unstable : Finset ((Fin 4 × ι) × R)),
        (∀ p, |(X - clipE (-1) 2 (A X + β • v (replicaMean X))) p| ≤
          Car * ε + β * |w p - v (replicaMean X) p| +
            (if p ∈ unstable then 3 * β * B₁ else 0) + (if p ∈ failed then 3 else 0)) ∧
        (unstable.card : ℝ) ≤ q₀ * Fintype.card ((Fin 4 × ι) × R) ∧
        (failed.card : ℝ) ≤ θ * Fintype.card ((Fin 4 × ι) × R) ∧
        repNorm (w - v (replicaMean X)) < cstar * κ / 100)
    (r₀ : R) :
    ∃ P ∈ ends, ((Finset.univ.filter fun j => roundHalf (replicaMean X ((0, j), r₀)) ≠
      word P j).card : ℝ) / Fintype.card ι ≤ 4 * (10 * τ) ^ 2 := by
  refine decoding_core A hκ hκ1 hAK hgap v hvK ends word hendsK hword hdisp X
    (fun hfar => ?_) r₀
  obtain ⟨w, failed, unstable, hpt, hU, hF, hest⟩ := hcones hfar
  have h := fine_residual_bound _ w (v (replicaMean X)) failed unstable hCar hε hβ hB hq hθ
    hpt hU hF hest hq₀ hfine
  have h0 := repNorm_nonneg (X - clipE (-1) 2 (A X + β • v (replicaMean X)))
  linarith

end PcpForPpad
