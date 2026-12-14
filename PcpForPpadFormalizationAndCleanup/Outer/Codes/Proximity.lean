import PcpForPpadFormalizationAndCleanup.Outer.Codes.Square

namespace PcpForPpad.Outer.Square
open Walk Finset Repair
open scoped BigOperators Classical
noncomputable section

variable {V D U K : Type} [Field K] [Fintype D] [Fintype V] [Nonempty V] [Nonempty D]
  (S : Square V D U K)

/-- Auxiliary. -/
def reject (x : Grid V D U K) := {v | ∃ s, S.checks.rejects x (s,v)}

/-- Auxiliary. -/
def Exact (x : Grid V D U K) := ∀ v, ¬S.checks.rejects x v

/-- Auxiliary. -/
def dist (x y : Grid V D U K) := density {v | ∃ s, x (s,v) ≠ y (s,v)}

omit [Nonempty D] [Nonempty V] in
lemma rejection (x : Grid V D U K) :
    (S.checks.bad x : ℝ) / Fintype.card (Part × V) ≤ density (S.reject x) := by
  let f := fun v => flag (S.checks.rejects x v)
  have he : (S.checks.bad x : ℝ) / Fintype.card (Part × V) =
      𝔼 v, (f v : ℝ) := by simp [Checks.bad,f,Fintype.expect_eq_sum_div_card]
  rw [he,expect_pair]
  apply expect_le univ_nonempty
  intro i _
  apply expect_le_expect
  intro v _
  by_cases h : S.checks.rejects x (i,v)
  · have hh : v ∈ S.reject x := ⟨i,h⟩
    simp [f,flag,h,hit,hh]
  · simpa [f,flag,h] using hit_nonneg (S.reject x) v

omit [Field K] [Nonempty D] [Nonempty V] in
lemma packing (x y : Grid V D U K) :
    dist x y ≤ (edits x y : ℝ) / Fintype.card V := by
  let f := fun v => flag (x v ≠ y v)
  have he : (edits x y : ℝ) / Fintype.card V = 𝔼 v, ∑ s, (f (s,v) : ℝ) := by
    rw [edits,Fintype.sum_prod_type,sum_comm]
    simp [f,Fintype.expect_eq_sum_div_card]
  rw [he]
  apply expect_le_expect
  intro v _
  by_cases h : ∃ s, x (s,v) ≠ y (s,v)
  · obtain ⟨s,hs⟩ := h
    exact le_trans (b := (f (s,v) : ℝ)) (by simp [f,flag,hs,hit,Set.indicator]; split <;> norm_num)
      (single_le_sum (f := fun s => (f (s,v) : ℝ)) (fun _ _ => by positivity) (mem_univ _))
  · simp [hit,h]
    positivity

omit [Nonempty V] [Fintype V] in
lemma discrete (x : Grid V D U K) (v : Part × V) :
    S.rate x v ≤ Fintype.card D * S.rate x v^2 := by
  rw [rate_eq]
  let k := S.checks.localCost x v (x v)
  have h : (k : ℝ) ≤ k^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k
  field_simp
  exact h

omit [Nonempty D] [Nonempty V] in
lemma average (x : Grid V D U K) : (𝔼 v, S.rate x v) =
    (S.checks.total x : ℝ) / Fintype.card D / Fintype.card (Part × V) := by
  simp only [Fintype.expect_eq_sum_div_card,rate_eq,← sum_div,Checks.total,Nat.cast_sum]

/-- Paper: `lem:outer-repair`, `thm:outer-codes`.

[Final Version, Conflict repair, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28)
[Final Version, Outer codes, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem proximity {C l : ℝ} (hc : 0 < C) (hl : 0 ≤ l) (hb : l ≤ 1/(8*C))
    (ha : ∀ s, (S.A.step s).Contracts l) (hb' : ∀ s, (S.B.step s).Contracts l)
    (ht : ∀ s, Agreement (S.A.code s) (S.B.code s) U C)
    (x : Grid V D U K) (hs : density (S.reject x) < 1/(64*C*Fintype.card D)) :
    ∃ y, S.Exact y ∧ dist x y ≤ 4*(1+4*Fintype.card D)*density (S.reject x) := by
  obtain ⟨y,hy,stable,edit,tot⟩ := S.checks.repair x 0 (by
    intro v
    constructor <;> intro i u c _ <;> simp)
  have he : 2 * Fintype.card (D ⊕ D) = 4 * Fintype.card D := by rw [Fintype.card_sum]; ring
  rw [he] at edit tot
  have hn : (𝔼 v, S.rate y v) ≤ 4*density (S.reject x) := by
    rw [average]
    apply le_trans _ (mul_le_mul_of_nonneg_left (S.rejection x) (by norm_num : (0:ℝ) ≤ 4))
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (tot.trans_eq (by ring) : S.checks.total y ≤ 4*S.checks.bad x*Fintype.card D)
  have hv : (𝔼 v, S.rate y v) = 0 := by
    apply stable_zero S.A.flip S.A.step S.B.flip S.B.step ha hb' hc hl hb _
      (fun v => add_nonneg (density_nonneg _) (density_nonneg _)) (S.discrete y)
      (S.stable_bound hc.le ht y hy stable)
    apply lt_of_le_of_lt hn
    rw [show (1:ℝ)/(16*C*Fintype.card D) = 4*(1/(64*C*Fintype.card D)) by ring]
    exact mul_lt_mul_of_pos_left hs (by norm_num)
  have hz : S.checks.total y = 0 := by
    rw [average] at hv
    simpa [div_eq_zero_iff, Fintype.card_ne_zero] using hv
  refine ⟨y,fun v h => ?_,(packing x y).trans ?_⟩
  · obtain ⟨i,hi⟩ := h.resolve_left (not_not.mpr (hy v))
    have low : 1 ≤ S.checks.total y := by
      apply le_trans _ (single_le_sum (f := fun v => S.checks.localCost y v (y v))
        (fun _ _ => Nat.zero_le _) (mem_univ v))
      apply le_trans _ (single_le_sum
        (f := fun i => flag (S.checks.fails i v (y v) (y (S.checks.dst i v))))
        (fun _ _ => Nat.zero_le _) (mem_univ i))
      simp [flag,hi]
    omega
  · apply le_trans _ (mul_le_mul_of_nonneg_left (S.rejection x)
      (by positivity : 0 ≤ (4:ℝ)*(1+4*Fintype.card D)))
    rw [Fintype.card_prod,Nat.cast_mul,show (Fintype.card Part : ℝ) = 4 by simp [Part]]
    rw [show (4:ℝ)*(1+4*Fintype.card D)*(S.checks.bad x / (4*Fintype.card V)) =
        (1+4*Fintype.card D)*S.checks.bad x / Fintype.card V by ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast edit) (by positivity)

end
end PcpForPpad.Outer.Square
