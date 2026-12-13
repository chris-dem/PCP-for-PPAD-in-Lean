import PcpForPpadFormalizationAndCleanup.Soundness.Displacement

namespace PcpForPpad

variable {K Z α : Type} [Fintype K] [Fintype Z] [Nonempty K] [Nonempty Z] [DecidableEq α]

lemma relDist_mul_card (x y : K → α) :
    relDist x y * Fintype.card K = ∑ i, if x i ≠ y i then (1 : ℝ) else 0 := by
  rw [relDist, div_mul_cancel₀ _ (by positivity), ← Finset.sum_filter]
  simp

omit [Nonempty K] in
lemma relDist_eq (x y : K → α) : relDist x y = (hammingDist x y : ℝ) / Fintype.card K := rfl

/-- Paper: `lem:distance`.

[Final Version, Joint error bounds, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem relDist_metric (x y z : K → α) :
    0 ≤ relDist x y ∧ relDist x y ≤ 1 ∧ (relDist x y = 0 ↔ x = y) ∧
    relDist x y = relDist y x ∧ relDist x z ≤ relDist x y + relDist y z := by
  simp only [relDist_eq]
  have hc : (0 : ℝ) < Fintype.card K := by positivity
  refine ⟨by positivity, (div_le_one hc).2 ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hammingDist_le_card_fintype
  · simp [div_eq_zero_iff, hc.ne', hammingDist_eq_zero]
  · rw [hammingDist_comm x y]
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hammingDist_triangle x y z) hc.le

/-- The support of an error in the whole tuple is the union of the supports.
Paper: `lem:distance`.

[Final Version, Joint error bounds, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem joint_errors {J : Type} [Fintype J] [DecidableEq J] (x y : J → K → α) :
    relDist (fun i j => x j i) (fun i j => y j i) ≤ ∑ j, relDist (x j) (y j) := by
  classical
  unfold relDist
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : (Finset.univ.filter fun i => (fun j => x j i) ≠ (fun j => y j i)) =
      Finset.univ.biUnion (fun j => Finset.univ.filter fun i => x j i ≠ y j i) := by
    ext i
    simp [funext_iff]
  rw [he]
  exact_mod_cast Finset.card_biUnion_le

/-- Paper: `lem:blocks`.

[Final Version, Block error counting, p. 9](../../paper/PCP-for-PPAD-final.pdf#page=9) -/
theorem block_bound {β : Type} [DecidableEq β] (u : K → α) (enc : α → Z → β)
    (dec : (Z → β) → α) (y : K × Z → β) {r : ℝ}
    (hdec : ∀ s z, relDist z (enc s) < r → dec z = s) :
    r * relDist (fun i => dec (fun j => y (i, j))) u ≤
      relDist y (fun ij => enc (u ij.1) ij.2) := by
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card (K × Z) : ℝ) by positivity)
  rw [relDist_mul_card y, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← mul_assoc, mul_assoc r, relDist_mul_card, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← relDist_mul_card (fun j => y (i, j)) (enc (u i))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  split_ifs with hbad
  · rw [mul_one]
    exact le_of_not_gt fun hlt => hbad (hdec _ _ hlt)
  · rw [mul_zero]
    unfold relDist
    positivity

/-- Paper: `lem:distance`.

[Final Version, Joint error bounds, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem recover_concat {β γ : Type} [DecidableEq β] (u : K → α)
    (enc : α → Z → β) (dec : (Z → β) → α) (outer : (K → α) → γ)
    (y : K × Z → β) {r t : ℝ} (hr : 0 < r)
    (hdec : ∀ s z, relDist z (enc s) < r → dec z = s)
    (hout : ∀ z, relDist z u < t → outer z = outer u)
    (h : relDist y (fun ij => enc (u ij.1) ij.2) < r * t) :
    outer (fun i => dec (fun j => y (i, j))) = outer u :=
  hout _ (lt_of_mul_lt_mul_left ((block_bound u enc dec y hdec).trans_lt h) hr.le)

/-- Count a full radius of bit errors for every incorrectly decoded symbol.
Paper: `lem:blocks`.

[Final Version, Block error counting, p. 9](../../paper/PCP-for-PPAD-final.pdf#page=9) -/
theorem recover_blocks (u : K → α) (enc : α → Z → Bool) (dec : (Z → Bool) → α)
    (y : K × Z → Bool) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hdec : ∀ s z, relDist z (enc s) < r → dec z = s)
    (h : relDist y (fun ij => enc (u ij.1) ij.2) < r * t / 2) :
    relDist (fun i => dec (fun j => y (i, j))) u < t := by
  have hc := block_bound u enc dec y hdec
  exact lt_of_mul_lt_mul_left (hc.trans_lt (h.trans (half_lt_self (mul_pos hr ht)))) hr.le

end PcpForPpad
