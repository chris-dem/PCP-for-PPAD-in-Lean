import Mathlib

/-!
# Counting the charges (Lemma 6.3)

The counting behind Lemma 6.3 of the paper, in an abstract form: the objects are
finite sets, and the circuit properties the paper uses (direct cones have disjoint
gate sets; invocations have disjoint gate sets and disjoint read occurrences; the
gate count is at most `C_tot` times the number of outputs; cohorts have
`K_c ≤ C_K G₀` outputs) are hypotheses.

* `card_many_bad_le`, `card_many_bad_le_real`: among items with disjoint bad sets,
  few have many bad elements (behind parts (i), (ii) and (v)).
* `charges_failed_cones`: part (i).
* `charges_overloaded_cohorts`: part (ii).
* `charges_excessive_deviation`: part (iii) (Markov's inequality).
* `grid_near_count`: the grid count behind part (iv).
* `charges_spoiled_cohorts`: part (v).
-/

namespace PcpForPpad

open Finset

section Threshold

variable {ι G : Type*} [DecidableEq G]

/-- **Threshold counting.** If items have pairwise disjoint sets of bad elements
inside `bad`, then `(t + 1)` times the number of items with more than `t` bad
elements is at most `|bad|`.

Paper: `lem:charges`.

[Lemma 6.3 (Deterministic charges), p. 26](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=26) -/
theorem card_many_bad_le (items : Finset ι) (badOf : ι → Finset G)
    (hdisj : (items : Set ι).PairwiseDisjoint badOf) (bad : Finset G)
    (hsub : ∀ i ∈ items, badOf i ⊆ bad) (t : ℕ) :
    (t + 1) * (items.filter fun i => t < (badOf i).card).card ≤ bad.card := by
  set S := items.filter fun i => t < (badOf i).card
  have hS : S ⊆ items := filter_subset _ _
  calc (t + 1) * S.card = ∑ _i ∈ S, (t + 1) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S, (badOf i).card :=
        sum_le_sum fun i hi => (mem_filter.1 hi).2
    _ = (S.biUnion badOf).card :=
        (card_biUnion (hdisj.subset (by exact_mod_cast hS))).symm
    _ ≤ bad.card := card_le_card (biUnion_subset.2 fun i hi => hsub i (hS hi))

/-- **Threshold counting, real threshold.** For `t ≥ 0`, `t` times the number of
items with more than `t` bad elements is at most `|bad|`.

Paper: `lem:charges`.

[Lemma 6.3 (Deterministic charges), p. 26](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=26) -/
theorem card_many_bad_le_real (items : Finset ι) (badOf : ι → Finset G)
    (hdisj : (items : Set ι).PairwiseDisjoint badOf) (bad : Finset G)
    (hsub : ∀ i ∈ items, badOf i ⊆ bad) {t : ℝ} (ht : 0 ≤ t) :
    t * ((items.filter fun i => t < (badOf i).card).card : ℝ) ≤ bad.card := by
  set S := items.filter fun i => t < (badOf i).card
  have hS : S ⊆ items := filter_subset _ _
  have h1 : t * (S.card : ℝ) ≤ ∑ i ∈ S, ((badOf i).card : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => (mem_filter.1 hi).2.le
  have h2 : ∑ i ∈ S, ((badOf i).card : ℝ) = ((S.biUnion badOf).card : ℝ) := by
    rw [card_biUnion (hdisj.subset (by exact_mod_cast hS))]; push_cast; rfl
  have h3 : (S.biUnion badOf).card ≤ bad.card :=
    card_le_card (biUnion_subset.2 fun i hi => hsub i (hS hi))
  have := ht
  calc t * (S.card : ℝ) ≤ _ := h1
    _ = _ := h2
    _ ≤ bad.card := by exact_mod_cast h3

end Threshold

/-- **Lemma 6.3 (i).** Direct cones have pairwise disjoint gate sets. If at most
`δ |T|` gates fail and `|T| ≤ C_tot · #cones`, then at most `C_tot δ · #cones` cones
contain a failed gate.

Paper: `lem:charges`.

[Lemma 6.3 (Deterministic charges), p. 26](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=26) -/
theorem charges_failed_cones {Cone G : Type*} [DecidableEq G] (cones : Finset Cone)
    (gatesOf : Cone → Finset G) (hdisj : (cones : Set Cone).PairwiseDisjoint gatesOf)
    (failed : Finset G) {δ Ctot : ℝ} {T : ℕ}
    (hfailed : (failed.card : ℝ) ≤ δ * T) (hT : (T : ℝ) ≤ Ctot * cones.card) (hδ : 0 ≤ δ) :
    ((cones.filter fun c => (gatesOf c ∩ failed).Nonempty).card : ℝ) ≤
      Ctot * δ * cones.card := by
  have hdisj' : (cones : Set Cone).PairwiseDisjoint fun c => gatesOf c ∩ failed :=
    hdisj.mono fun c => inter_subset_left
  have h := card_many_bad_le cones (fun c => gatesOf c ∩ failed) hdisj' failed
    (fun c _ => inter_subset_right) 0
  have hfilter : (cones.filter fun c => (gatesOf c ∩ failed).Nonempty) =
      cones.filter fun c => 0 < (gatesOf c ∩ failed).card := by
    congr 1; ext c; exact card_pos.symm
  rw [hfilter]
  have h' : ((cones.filter fun c => 0 < (gatesOf c ∩ failed).card).card : ℝ) ≤ failed.card := by
    simpa using (show ((cones.filter fun c => 0 < (gatesOf c ∩ failed).card).card : ℝ) ≤
      failed.card by exact_mod_cast (by simpa using h))
  calc _ ≤ (failed.card : ℝ) := h'
    _ ≤ δ * T := hfailed
    _ ≤ δ * (Ctot * cones.card) := mul_le_mul_of_nonneg_left hT hδ
    _ = Ctot * δ * cones.card := by ring

/-- **Lemma 6.3 (ii).** Invocations have pairwise disjoint gate sets, and each
charges the `K_c ≤ C_K G₀` outputs of its cohort. If at most `δ |T|` gates fail and
`|T| ≤ C_tot · #outputs`, then the outputs charged for invocations with more than
`δ_g G₀` failed gates number at most `C_K C_tot δ / δ_g · #outputs`.

Paper: `lem:charges`.

[Lemma 6.3 (Deterministic charges), p. 26](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=26) -/
theorem charges_overloaded_cohorts {Inv G : Type*} [DecidableEq G] (invs : Finset Inv)
    (gatesOf : Inv → Finset G) (hdisj : (invs : Set Inv).PairwiseDisjoint gatesOf)
    (failed : Finset G) {δ δg G₀ Kc CK Ctot : ℝ} {T outputs : ℕ}
    (hfailed : (failed.card : ℝ) ≤ δ * T) (hT : (T : ℝ) ≤ Ctot * outputs)
    (hδ : 0 ≤ δ) (hδg : 0 < δg) (hG₀ : 0 < G₀) (hKc0 : 0 ≤ Kc) (hKc : Kc ≤ CK * G₀) :
    Kc * ((invs.filter fun i => δg * G₀ < (gatesOf i ∩ failed).card).card : ℝ) ≤
      CK * Ctot * δ / δg * outputs := by
  have hdisj' : (invs : Set Inv).PairwiseDisjoint fun i => gatesOf i ∩ failed :=
    hdisj.mono fun i => inter_subset_left
  set n : ℝ := ((invs.filter fun i => δg * G₀ < (gatesOf i ∩ failed).card).card : ℝ)
  have h := card_many_bad_le_real invs (fun i => gatesOf i ∩ failed) hdisj' failed
    (fun i _ => inter_subset_right) (t := δg * G₀) (by positivity)
  have hn : δg * G₀ * n ≤ δ * Ctot * outputs := by
    calc δg * G₀ * n ≤ failed.card := h
      _ ≤ δ * T := hfailed
      _ ≤ δ * (Ctot * outputs) := mul_le_mul_of_nonneg_left hT hδ
      _ = δ * Ctot * outputs := by ring
  have hn0 : 0 ≤ n := by positivity
  have hCK : 0 ≤ CK := by
    by_contra hneg; nlinarith [not_le.1 hneg]
  calc Kc * n ≤ CK * G₀ * n := mul_le_mul_of_nonneg_right hKc hn0
    _ = CK / δg * (δg * G₀ * n) := by field_simp
    _ ≤ CK / δg * (δ * Ctot * outputs) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = CK * Ctot * δ / δg * outputs := by ring

/-- **Lemma 6.3 (iii), Markov's inequality.** The number of coordinates where `Y`
exceeds `ω` in absolute value is at most `∑ Y² / ω²`. With `Y = X - X̄` this counts
the excessive-deviation reads.

Paper: `lem:charges`.

[Lemma 6.3 (Deterministic charges), p. 26](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=26) -/
theorem charges_excessive_deviation {ι : Type*} [Fintype ι] (Y : ι → ℝ) {ω : ℝ} (hω : 0 < ω) :
    ((univ.filter fun p => ω < |Y p|).card : ℝ) ≤ (∑ p, Y p ^ 2) / ω ^ 2 := by
  rw [le_div_iff₀ (by positivity), card_eq_sum_ones, Nat.cast_sum, sum_mul]
  calc ∑ p ∈ univ.filter (fun p => ω < |Y p|), ((1 : ℕ) : ℝ) * ω ^ 2
      ≤ ∑ p ∈ univ.filter (fun p => ω < |Y p|), Y p ^ 2 := by
        apply sum_le_sum
        intro p hp
        rw [mem_filter] at hp
        have : ω ^ 2 ≤ |Y p| ^ 2 := pow_le_pow_left₀ hω.le hp.2.le 2
        simpa [sq_abs] using this
    _ ≤ ∑ p, Y p ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => sq_nonneg _)

/-- **The grid count behind Lemma 6.3 (iv).** On a uniform grid `a + j s`,
`j < D`, at most `2r/s + 1` points lie within `r` of any fixed value `t`. So a
uniformly random offset puts a fixed value within `4ω` of a threshold with
probability at most `(8ω/s + 1)/D`.

Paper: `lem:charges`.

[Lemma 6.3 (Deterministic charges), p. 26](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=26) -/
theorem grid_near_count (a s t r : ℝ) (hs : 0 < s) (hr : 0 ≤ r) (D : ℕ) :
    (((range D).filter fun j : ℕ => |t - (a + (j : ℝ) * s)| ≤ r).card : ℝ) ≤ 2 * r / s + 1 := by
  set S := (range D).filter fun j : ℕ => |t - (a + (j : ℝ) * s)| ≤ r
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]; positivity
  have hbounds : ∀ j ∈ S, (t - r - a) / s ≤ j ∧ (j : ℝ) ≤ (t + r - a) / s := by
    intro j hj
    have := (mem_filter.1 hj).2
    rw [abs_le] at this
    constructor
    · rw [div_le_iff₀ hs]; linarith [this.2]
    · rw [le_div_iff₀ hs]; linarith [this.1]
  have hsub : S ⊆ Icc (S.min' h) (S.max' h) := fun j hj =>
    mem_Icc.2 ⟨S.min'_le j hj, S.le_max' j hj⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hle : S.min' h ≤ S.max' h := S.min'_le _ (S.max'_mem h)
  have hc : (S.card : ℝ) ≤ (S.max' h : ℝ) + 1 - S.min' h := by
    have : S.card ≤ S.max' h + 1 - S.min' h := hcard
    have h' : ((S.max' h + 1 - S.min' h : ℕ) : ℝ) = (S.max' h : ℝ) + 1 - S.min' h := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h']; exact_mod_cast this
  have h1 := (hbounds _ (S.max'_mem h)).2
  have h2 := (hbounds _ (S.min'_mem h)).1
  have : (t + r - a) / s - (t - r - a) / s = 2 * r / s := by ring
  linarith

/-- **Lemma 6.3 (v).** Invocations have pairwise disjoint sets of external read
occurrences, and each charges the `K_c ≤ C_K G₀` outputs of its cohort. The outputs
charged for invocations with more than `γ_g G₀` spoiled reads number at most
`C_K / γ_g` times the number of spoiled reads.

Paper: `lem:charges`.

[Lemma 6.3 (Deterministic charges), p. 26](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=26) -/
theorem charges_spoiled_cohorts {Inv O : Type*} [DecidableEq O] (invs : Finset Inv)
    (readsOf : Inv → Finset O) (hdisj : (invs : Set Inv).PairwiseDisjoint readsOf)
    (spoiled : Finset O) {γg G₀ Kc CK : ℝ}
    (hγg : 0 < γg) (hG₀ : 0 < G₀) (hKc0 : 0 ≤ Kc) (hKc : Kc ≤ CK * G₀) :
    Kc * ((invs.filter fun i => γg * G₀ < (readsOf i ∩ spoiled).card).card : ℝ) ≤
      CK / γg * spoiled.card := by
  have hdisj' : (invs : Set Inv).PairwiseDisjoint fun i => readsOf i ∩ spoiled :=
    hdisj.mono fun i => inter_subset_left
  set n : ℝ := ((invs.filter fun i => γg * G₀ < (readsOf i ∩ spoiled).card).card : ℝ)
  have h := card_many_bad_le_real invs (fun i => readsOf i ∩ spoiled) hdisj' spoiled
    (fun i _ => inter_subset_right) (t := γg * G₀) (by positivity)
  have hn0 : 0 ≤ n := by positivity
  have hCK : 0 ≤ CK := by
    by_contra hneg; nlinarith [not_le.1 hneg]
  calc Kc * n ≤ CK * G₀ * n := mul_le_mul_of_nonneg_right hKc hn0
    _ = CK / γg * (γg * G₀ * n) := by field_simp
    _ ≤ CK / γg * spoiled.card := mul_le_mul_of_nonneg_left h (by positivity)

end PcpForPpad
