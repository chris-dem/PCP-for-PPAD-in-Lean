import PcpForPpadFormalizationAndCleanup.Soundness.Constants

/-! # The last rational choices after the grid and synchronization radius are fixed -/
namespace PcpForPpad

/-- Uniform upstream choices. The overload coefficient includes the cohort loss.
Paper: `def:budget-data`.

[Final Version, Uniform tolerances, p. 7](../../paper/PCP-for-PPAD-final.pdf#page=7) -/
structure BudgetInputs where
  κ : ℝ
  c : ℝ
  B : ℝ
  stepMax : ℝ
  sync : ℝ
  ar : ℝ
  total : ℝ
  unstable : ℝ
  tolerance : ℝ
  margin : ℝ
  overload : ℝ
  gadget : ℝ
  gap_pos : 0 < κ
  gap_le : κ ≤ 1
  displacement_pos : 0 < c
  bound_nonneg : 0 ≤ B
  step_pos : 0 < stepMax
  sync_pos : 0 < sync
  ar_nonneg : 0 ≤ ar
  total_nonneg : 0 ≤ total
  unstable_pos : 0 < unstable
  small : 20 * (B + 1) * Real.sqrt unstable < c * κ / 20
  tol_pos : 0 < tolerance
  margin_pos : 0 < margin
  overload_nonneg : 0 ≤ overload
  gadget_pos : 0 < gadget

/-- Paper: `def:budget-data`.

[Final Version, Uniform tolerances, p. 7](../../paper/PCP-for-PPAD-final.pdf#page=7) -/
structure RationalBudgets where
  β : ℚ
  ε : ℚ
  δ : ℚ

/-- Paper: `def:budget-data`.

[Final Version, Uniform tolerances, p. 7](../../paper/PCP-for-PPAD-final.pdf#page=7) -/
structure BudgetConditions (p : BudgetInputs) (b : RationalBudgets) : Prop where
  beta_pos : 0 < b.β
  beta_le : (b.β : ℝ) ≤ p.stepMax
  scale : (b.β : ℝ) * p.B / 3 ≤ 1
  step : 4 * (b.β : ℝ) * p.B / p.κ < p.sync / 2
  eps_pos : 0 < b.ε
  eps_small : b.ε < 1 / 10
  tol : (b.ε : ℝ) ≤ p.tolerance
  margin : (b.ε : ℝ) < p.margin / 1000
  delta_pos : 0 < b.δ
  delta_small : b.δ < 1
  overload : p.overload * (b.δ : ℝ) / p.gadget < p.unstable / 20
  coarse : (4 * (b.β : ℝ) * p.B + 2 * p.ar * b.ε +
    6 * Real.sqrt (p.total * b.δ)) / p.κ < p.sync
  fine : 2 * p.ar * (b.ε : ℝ) + 6 * Real.sqrt (p.total * b.δ) < b.β * p.c * p.κ / 20

/-- Paper: `lem:rational`.

[Final Version, Rational budgets, p. 7](../../paper/PCP-for-PPAD-final.pdf#page=7) -/
theorem rational_budgets_satisfiable (p : BudgetInputs) :
    ∃ b, BudgetConditions p b := by
  have hk := p.gap_pos
  have hs := p.sync_pos
  have hB := p.bound_nonneg
  have hg := p.gadget_pos
  have ho := p.overload_nonneg
  have hu := p.unstable_pos
  obtain ⟨β, hb, hb'⟩ := exists_rat_btwn (lt_min p.step_pos
    (lt_min (by positivity : 0 < 3 / (p.B + 1))
      (by positivity : 0 < p.sync * p.κ / (8 * (p.B + 1)))))
  obtain ⟨hbmax, hbscale, hbs⟩ := (lt_min_iff.mp hb').imp_right lt_min_iff.mp
  rw [lt_div_iff₀ (by positivity)] at hbscale hbs
  have hstep : 4 * (β : ℝ) * p.B / p.κ < p.sync / 2 := by
    rw [div_lt_iff₀ hk]
    linarith
  obtain ⟨e, d, he, hd, hc, hf⟩ := budgets_satisfiable hb p.displacement_pos hk hB
    p.ar_nonneg p.total_nonneg hstep
  obtain ⟨ε, hε, hε'⟩ := exists_rat_btwn (lt_min he
    (lt_min (by norm_num : (0 : ℝ) < 1/10) (lt_min p.tol_pos
      (div_pos p.margin_pos (by norm_num : (0:ℝ) < 1000)))))
  obtain ⟨δ, hδ, hδ'⟩ := exists_rat_btwn (lt_min hd (lt_min zero_lt_one
    (by positivity : 0 < p.unstable * p.gadget / (20 * (p.overload + 1)))))
  simp only [lt_min_iff] at hε' hδ'
  obtain ⟨he', hten, htol, hm⟩ := hε'
  obtain ⟨hd', hone, hload⟩ := hδ'
  have ha := mul_le_mul_of_nonneg_left he'.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.ar_nonneg)
  have ht := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd'.le p.total_nonneg)
  refine ⟨⟨β, ε, δ⟩, ?_⟩
  constructor <;> dsimp only
  · exact_mod_cast hb
  · exact hbmax.le
  · linarith
  · exact hstep
  · exact_mod_cast hε
  · apply (Rat.cast_lt (K := ℝ)).mp; push_cast; exact hten
  · exact htol.le
  · exact hm
  · exact_mod_cast hδ
  · exact_mod_cast hone
  · rw [div_lt_iff₀ hg]
    rw [lt_div_iff₀ (by positivity)] at hload
    linarith
  · rw [div_lt_iff₀ hk] at hc ⊢
    linarith
  · linarith

end PcpForPpad
