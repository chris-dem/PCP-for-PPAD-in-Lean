import Mathlib

/-!
# The constant bookkeeping of the soundness argument

Three pieces of arithmetic that the paper uses to close its argument, checked here:

* `fine_budget_closes`: the fine residual bound is below `β c_* κ / 2`.
* `budgets_satisfiable`: the final tolerance `ε` and failure fraction `δ` can be
  chosen (the paper's "each inequality has slack at `ε = δ = 0`").
* `uncertainty_halves`: the outer correction map at least halves the uncertain set.
-/

namespace PcpForPpad

/-- **The fine budget closes.** With `20 (B₁+1) √q₀ < c_* κ / 20` and the fine
budget `2 C_ar ε + 6 √(C_tot δ) < β c_* κ / 20`, the bound obtained for the fine
residual, `β (c_* κ / 20 + 6 B₁ √q₀) + (2 C_ar ε + 6 √(C_tot δ))`, is below
`β c_* κ / 2`. Here `slack` stands for `2 C_ar ε + 6 √(C_tot δ)`.

Paper: `lem:fine-residual`.

[Lemma 6.6 (Fine residual), p. 27](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=27) -/
theorem fine_budget_closes {β cstar κ B₁ sq₀ slack : ℝ}
    (hβ : 0 < β) (hB : 0 ≤ B₁) (hq : 0 ≤ sq₀)
    (hq₀ : 20 * (B₁ + 1) * sq₀ < cstar * κ / 20)
    (hslack : slack < β * cstar * κ / 20) :
    β * (cstar * κ / 20 + 6 * B₁ * sq₀) + slack < β * cstar * κ / 2 := by
  have h1 : B₁ * sq₀ ≤ (B₁ + 1) * sq₀ := by nlinarith
  have h2 : 6 * B₁ * sq₀ < 6 * (cstar * κ / 400) := by nlinarith
  have hck : 0 < cstar * κ := by nlinarith
  have h3 : β * (6 * B₁ * sq₀) < β * (6 * (cstar * κ / 400)) :=
    mul_lt_mul_of_pos_left h2 hβ
  have h4 : 0 < β * (cstar * κ) := mul_pos hβ hck
  nlinarith

/-- **The last two constants exist.** Given the synchronization radius and the step
size (`4 β B₁ / κ < d_sync / 2`), there are `ε, δ > 0` meeting both the coarse budget
`(4 β B₁ + 2 C_ar ε + 6 √(C_tot δ)) / κ < d_sync` and the fine budget
`2 C_ar ε + 6 √(C_tot δ) < β c_* κ / 20`.

Paper: `lem:budgets`, `eq:coarse-budget`, `eq:fine-budget`.

[Lemma 6.4 (The last two budgets can be met), p. 27](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=27)
[Eq. (6.2), p. 27](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=27)
[Eq. (6.3), p. 27](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=27) -/
theorem budgets_satisfiable {β cstar κ B₁ dsync Car Ctot : ℝ}
    (hβ : 0 < β) (hc : 0 < cstar) (hκ : 0 < κ) (hB₁ : 0 ≤ B₁) (hCar : 0 ≤ Car) (hCtot : 0 ≤ Ctot)
    (hstep : 4 * β * B₁ / κ < dsync / 2) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      (4 * β * B₁ + 2 * Car * ε + 6 * Real.sqrt (Ctot * δ)) / κ < dsync ∧
      2 * Car * ε + 6 * Real.sqrt (Ctot * δ) < β * cstar * κ / 20 := by
  -- `s` is the smaller of the two available slacks
  set s := min (dsync * κ / 2 - 4 * β * B₁) (β * cstar * κ / 20) with hs
  have hs1 : 0 < dsync * κ / 2 - 4 * β * B₁ := by
    rw [div_lt_iff₀ hκ] at hstep; nlinarith
  have hs2 : 0 < β * cstar * κ / 20 := by positivity
  have hspos : 0 < s := lt_min hs1 hs2
  refine ⟨s / (8 * (Car + 1)), s ^ 2 / (144 * (Ctot + 1)), by positivity, by positivity, ?_⟩
  -- both slack terms are below `s / 4` and `s / 2`
  have hε : 2 * Car * (s / (8 * (Car + 1))) ≤ s / 4 := by
    rw [show 2 * Car * (s / (8 * (Car + 1))) = s / 4 * (Car / (Car + 1)) by
      field_simp; ring]
    have : Car / (Car + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have hδ : 6 * Real.sqrt (Ctot * (s ^ 2 / (144 * (Ctot + 1)))) ≤ s / 2 := by
    have hin : Ctot * (s ^ 2 / (144 * (Ctot + 1))) ≤ (s / 12) ^ 2 := by
      rw [show Ctot * (s ^ 2 / (144 * (Ctot + 1))) = (s / 12) ^ 2 * (Ctot / (Ctot + 1)) by
        field_simp; ring]
      have : Ctot / (Ctot + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith [sq_nonneg (s / 12)]
    have := Real.sqrt_le_sqrt hin
    rw [Real.sqrt_sq (by positivity)] at this
    linarith
  have hsum : 2 * Car * (s / (8 * (Car + 1))) +
      6 * Real.sqrt (Ctot * (s ^ 2 / (144 * (Ctot + 1)))) < s := by linarith
  have hsa : s ≤ dsync * κ / 2 - 4 * β * B₁ := min_le_left _ _
  have hsb : s ≤ β * cstar * κ / 20 := min_le_right _ _
  constructor
  · have h0 : 0 ≤ 4 * β * B₁ := by positivity
    rw [div_lt_iff₀ hκ]; nlinarith
  · linarith

/-- **Uncertainty halves.** In the outer correction lemma, if the uncertain density
`u` is below `δ₁/4` and the Cayley spectral bound satisfies `λ ≤ δ₁/16`, then the
new uncertain density `2 λ² u / (δ₁/2 - u)²` is at most `u / 2` (in fact `u / 8`).

Paper: `lem:outer-uncertainty`.

[Lemma 8.4 (Outer uncertainty shrinkage; final inequality), p. 45](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=45) -/
theorem uncertainty_halves {δ₁ lam u : ℝ} (hδ : 0 < δ₁) (hu : 0 ≤ u) (hu1 : u < δ₁ / 4)
    (hl : 0 ≤ lam) (hl1 : lam ≤ δ₁ / 16) :
    2 * lam ^ 2 * u / (δ₁ / 2 - u) ^ 2 ≤ u / 2 := by
  have hden : δ₁ / 4 < δ₁ / 2 - u := by linarith
  have hd0 : 0 < δ₁ / 2 - u := by linarith
  rw [div_le_iff₀ (by positivity)]
  have hl2 : lam ^ 2 ≤ (δ₁ / 16) ^ 2 := pow_le_pow_left₀ hl hl1 2
  have hd2 : (δ₁ / 4) ^ 2 ≤ (δ₁ / 2 - u) ^ 2 := pow_le_pow_left₀ (by positivity) hden.le 2
  nlinarith [mul_le_mul_of_nonneg_left hl2 hu, mul_le_mul_of_nonneg_left hd2 hu]

end PcpForPpad
