import PcpForPpadFormalizationAndCleanup.Outer.Codes.Local

namespace PcpForPpad.Outer
open Walk Finset
open scoped BigOperators
noncomputable section

variable {V D J : Type} [Fintype V] [Fintype D] [Fintype J]

omit [Fintype V] in
lemma hit_nonneg (S : Set V) (x : V) : 0 ≤ hit S x := by
  simp [hit,Set.indicator]
  split <;> norm_num

lemma tail_count [Nonempty V] (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    density {x | t ≤ f x} ≤ (𝔼 x, f x)/t := by
  rw [le_div_iff₀ ht,density, expect_mul]
  apply expect_le_expect
  intro i _
  by_cases hi : t ≤ f i
  · simp [hit,hi]
  · simpa [hit,hi] using hf i

namespace Discrepancy
variable (X : V → D → J → Prop) (δ : ℝ)

/-- Auxiliary. -/
def column (j : J) := 𝔼 v, density {i | X v i j}

/-- Auxiliary. -/
def cells := 𝔼 j, column X j

/-- Auxiliary. -/
def marks := {v | δ ≤ ∑ i, density {j | X v i j}}

/-- Auxiliary. -/
def active (T : Finset J) := {v | ∃ i j, j ∈ T ∧ X v i j}

/-- Auxiliary. -/
def clean (d : ℝ) := ∀ v, v ∉ marks X δ → ∀ j, (∃ i, X v i j) →
  d ≤ density {i | X v i j}

/-- Auxiliary. -/
def reverse (P : Walk V D) := fun v i => X ((P i).symm v) i

variable [Nonempty V] [Nonempty D] [Nonempty J]

omit [Fintype J] [Nonempty V] [Nonempty J] [Nonempty D] in
lemma reverse_column (P : Walk V D) (j : J) : column (reverse X P) j = column X j := by
  unfold column density
  rw [expect_comm,expect_comm (f := fun v i => hit {i | X v i j} i)]
  apply expect_congr rfl
  intro i _
  apply Fintype.expect_equiv (P i).symm
  intro v
  by_cases h : X ((P i).symm v) i j <;> simp [hit,reverse,h]

omit [Nonempty D] in
/-- Paper: `lem:outer-tensor`.

[Final Version, Tensor agreement, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem marks_bound (hd : 0 < δ) :
    density (marks X δ) ≤ Fintype.card D * cells X / δ := by
  apply (tail_count _ (fun v => sum_nonneg fun _ _ => density_nonneg _) hd).trans_eq
  congr 1
  unfold cells column density
  rw [expect_comm (f := fun j v => 𝔼 i, hit {i | X v i j} i),mul_expect]
  apply expect_congr rfl
  intro v _
  rw [expect_comm (f := fun j i => hit {i | X v i j} i),Fintype.card_mul_expect]
  apply sum_congr rfl
  intro i _
  apply expect_congr rfl
  intro j _
  simp [hit,Set.indicator]

omit [Nonempty J] in
lemma growth [DecidableEq J] {d : ℝ} (hd : 0 < d) (hc : clean X δ d) (j : J) (T : Finset J) :
    density (active X (insert j T)) ≤
      density (active X T) + density (marks X δ) + column X j/d := by
  let S := {v | d ≤ density {i | X v i j}}
  have hs : active X (insert j T) ⊆ (active X T ∪ marks X δ) ∪ S := by
    rintro v ⟨i,u,hu,h⟩
    by_cases hm : v ∈ marks X δ
    · exact Or.inl (Or.inr hm)
    rcases mem_insert.mp hu with rfl|hu
    · exact Or.inr (hc v hm _ ⟨i,h⟩)
    exact Or.inl (Or.inl ⟨i,u,hu,h⟩)
  exact (density_mono hs).trans ((density_union _ _).trans (add_le_add (density_union _ _)
    (tail_count _ (fun _ => density_nonneg _) hd)))

variable {P : Walk V D} {l d : ℝ}

omit [Nonempty J] in
lemma active_bound (hp : P.Contracts l) (hl : 0 ≤ l) (hd : 0 < d) (hb : l ≤ d/16)
    (hc : clean X δ d) (T : Finset J) (ht : density (active (reverse X P) T) < d/4) :
    density (active X T) ≤ density (marks X δ) + density (active (reverse X P) T)/2 := by
  let R := active (reverse X P) T
  have hs : active X T ⊆ marks X δ ∪ (P.heavy R (d/2) ∪ P.back.heavy R (d/2)) := by
    rintro v ⟨i,j,hj,h⟩
    by_cases hm : v ∈ marks X δ
    · exact Or.inl hm
    right; left
    apply (half_le_self hd.le).trans ((hc v hm _ ⟨i,h⟩).trans _)
    apply expect_le_expect
    intro k _
    by_cases hk : X v k j
    · have hR : P k v ∈ R := ⟨k,j,hj,by simpa [reverse]⟩
      simp [hit,hk,hR]
    · simpa [hit,hk] using hit_nonneg R (P k v)
  exact (density_mono hs).trans ((density_union _ _).trans
    (add_le_add le_rfl (hp.outer R hd ht hl hb)))

/-- Grow the union one light column at a time. A single column cannot jump
past the range where both heavy-neighborhood inequalities apply.
Paper: `lem:outer-tensor`.

[Final Version, Tensor agreement, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem confined [DecidableEq J] (hp : P.Contracts l) (hl : 0 ≤ l) (hd : 0 < d)
    (hb : l ≤ d/16) (hδ : 0 < δ) (hx : clean X δ d) (hy : clean (reverse X P) δ d)
    (hs : Fintype.card D * cells X / δ < d/32)
    (T : Finset J) (ht : ∀ j ∈ T, column X j < d^2/16) :
    let b := Fintype.card D * cells X / δ
    density (active X T) ≤ 2*b ∧ density (active (reverse X P) T) ≤ 2*b := by
  let Y := reverse X P
  let b := Fintype.card D * cells X / δ
  have hm : density (marks X δ) ≤ b := marks_bound X δ hδ
  have hn : density (marks Y δ) ≤ b := by
    apply (marks_bound Y δ hδ).trans_eq
    simp [b,Y,cells,reverse_column]
  have hn0 := (density_nonneg _).trans hm
  have he : reverse Y P.back = X := by ext v i j; simp [reverse,Y,back]
  induction T using Finset.induction_on with
  | empty =>
    have zero (Z : V → D → J → Prop) : density (active Z ∅) = 0 := by simp [active,density,hit]
    simp only [zero,and_self]
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn0
  | @insert j T hj ih =>
    obtain ⟨hu,hv⟩ := ih (fun i hi => ht _ (mem_insert_of_mem hi))
    have hj' : column X j/d < d/16 := (div_lt_iff₀ hd).mpr
      (by nlinarith [ht j (mem_insert_self ..)])
    have left : density (active X (insert j T)) < d/4 :=
      (growth X δ hd hx j T).trans_lt (by unfold b at *; linarith)
    have right : density (active Y (insert j T)) < d/4 := by
      apply (growth Y δ hd hy j T).trans_lt
      rw [show column Y j = column X j from reverse_column ..]
      unfold b at *
      linarith
    have hu' := active_bound X δ hp hl hd hb hx _ right
    have hv' := active_bound Y δ hp.back hl hd hb hy (insert j T) (by rwa [he])
    rw [he] at hv'
    unfold Y b at *
    constructor <;> linarith

end Discrepancy
end
end PcpForPpad.Outer
