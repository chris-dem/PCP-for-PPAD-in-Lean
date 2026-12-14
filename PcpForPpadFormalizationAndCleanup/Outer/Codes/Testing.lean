import PcpForPpadFormalizationAndCleanup.Outer.Codes.Local

namespace PcpForPpad.Outer
open Walk Finset
open scoped BigOperators
noncomputable section

/-- Auxiliary. -/
abbrev Part := Fin 4

/-- Auxiliary. -/
def front (s : Part) := decide (s.val < 2)

/-- Auxiliary. -/
def opposite : Equiv.Perm Part :=
  Function.Involutive.toPerm (![2,3,0,1] : Part → Part) (by intro i; fin_cases i <;> rfl)

lemma front_opposite (s : Part) : front (opposite s) = !front s := by
  fin_cases s <;> rfl

/-- U is the whole row, including all columns and all slots. Transpose the
table and exchange the two part bits to view the second axis in the same form.
Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
structure Axis (V D U : Type) where
  moves : Walk V D
  twist : D → Equiv.Perm U
  checks : Bool → (D → U) → Prop

/-- Auxiliary. -/
abbrev Packed (V D U : Type) := V → Part → D → U

variable {V D U : Type} (A : Axis V D U)

namespace Axis

/-- Auxiliary. -/
def walk (s : Part) : Walk V D := if front s then A.moves else A.moves.back

/-- Auxiliary. -/
def pull (s : Part) (i : D) : Equiv.Perm U :=
  if front s then (A.twist i).symm else A.twist i

/-- Auxiliary. -/
def suggest (x : Packed V D U) (v : V) (s : Part) (i : D) :=
  A.pull s i (x (A.walk s i v) (opposite s) i)

/-- Auxiliary. -/
def Local (x : Packed V D U) := ∀ v s, A.checks (front s) (x v s)

/-- Auxiliary. -/
def Exact (x : Packed V D U) := A.Local x ∧ ∀ v s, A.suggest x v s = x v s

/-- Auxiliary. -/
def conflict (x : Packed V D U) (v : V) (s : Part) :=
  {i | A.suggest x v s i ≠ x v s i}

variable [Fintype V] [Fintype D]

/-- Auxiliary. -/
def error (x y : Packed V D U) (s : Part) := {v | x v s ≠ y v s}

/-- Auxiliary. -/
def distance (x y : Packed V D U) := 𝔼 s, density (error x y s)

/-- Auxiliary. -/
def packedDistance (x y : Packed V D U) := density {v | x v ≠ y v}

/-- Auxiliary. -/
def violations (x : Packed V D U) := 𝔼 s, 𝔼 v, density (A.conflict x v s)

omit [Fintype D] in
/-- Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem packing (x y : Packed V D U) :
    distance x y ≤ packedDistance x y ∧ packedDistance x y ≤ 4 * distance x y := by
  constructor
  · exact expect_le univ_nonempty fun s _ => density_mono fun v h e => h (congrFun e s)
  · have he : 4 * distance x y = ∑ s, density (error x y s) := by
      simpa [distance,Part] using Fintype.card_mul_expect (fun s => density (error x y s))
    rw [he,packedDistance]
    unfold density
    rw [← expect_sum_comm]
    apply expect_le_expect
    intro v _
    by_cases h : x v = y v
    · simp [hit,error,h]
    · obtain ⟨s,hs⟩ := Function.ne_iff.mp h
      have hh : v ∈ error x y s := hs
      exact le_trans (b := hit (error x y s) v) (by simp [hit,h,hh])
        (single_le_sum (f := fun i => hit (error x y i) v) (fun _ _ => by
          simp [hit, Set.indicator]; split <;> norm_num) (mem_univ s))

variable [Nonempty V] [Nonempty D] {l δ : ℝ}

/-- Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem near_code (hp : A.moves.Contracts l) (hl : 0 ≤ l)
    (hd : ∀ b, Separated (A.checks b) δ) {x y : Packed V D U}
    (hx : A.Local x) (hy : A.Exact y) :
    δ * distance x y ≤ A.violations x + 4*(distance x y)^2 + l * distance x y := by
  have hw (s) : (A.walk s).Contracts l := by
    unfold walk; split
    · exact hp
    · exact hp.back
  rw [add_assoc]
  apply le_trans _ (add_le_add_right (four_parts _ hw hl opposite (error x y)) _)
  unfold distance violations
  rw [mul_expect, ← expect_add_distrib]
  apply expect_le_expect
  intro s _
  rw [density,mul_expect, ← expect_add_distrib]
  apply expect_le_expect
  intro v _
  by_cases hv : v ∈ error x y s
  · rw [hit,Set.indicator_of_mem hv,mul_one,one_mul]
    apply (hd _ _ _ (hx v s) (hy.1 v s) hv).trans
    let T := {i | A.walk s i v ∈ error x y (opposite s)}
    have hs : {i | x v s i ≠ y v s i} ⊆ A.conflict x v s ∪ T := by
      intro i hi
      by_cases ht : i ∈ T
      · exact Or.inr ht
      left
      intro he
      have eq : x (A.walk s i v) (opposite s) = y (A.walk s i v) (opposite s) :=
        not_ne_iff.mp ht
      exact hi (he.symm.trans ((congrArg (A.pull s i) (congrFun eq i)).trans
        (congrFun (hy.2 v s) i)))
    exact (density_mono hs).trans (density_union _ _)
  · simp [hit,hv,density_nonneg]

/-- Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem support_gap (hp : A.moves.Contracts l) (hl : 0 ≤ l)
    (hd : ∀ b, Separated (A.checks b) δ) {x y : Packed V D U}
    (hx : A.Exact x) (hy : A.Exact y) (hne : x ≠ y) :
    (δ-l)/4 ≤ distance x y ∧ (δ-l)/4 ≤ packedDistance x y := by
  have hv : A.violations x = 0 := by simp [violations,conflict,hx.2,density,hit]
  have low := A.near_code hp hl hd hx.1 hy
  rw [hv] at low
  obtain ⟨v,hv'⟩ := Function.ne_iff.mp hne
  have pos : 0 < packedDistance x y := positive_density _ ⟨v,hv'⟩
  have pos' : 0 < distance x y := by linarith [(packing x y).2]
  have bound : (δ-l)/4 ≤ distance x y := le_of_mul_le_mul_right (by nlinarith) pos'
  exact ⟨bound,bound.trans (packing x y).1⟩

/-- Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem near_bound (hp : A.moves.Contracts l) (hl : 0 ≤ l) (hb : l ≤ δ/16) (hδ : 0 < δ)
    (hd : ∀ b, Separated (A.checks b) δ) {x y : Packed V D U}
    (hx : A.Local x) (hy : A.Exact y) (h : distance x y ≤ δ/16) :
    distance x y ≤ 2 * A.violations x / δ := by
  have h0 : 0 ≤ distance x y := expect_nonneg fun _ _ => density_nonneg _
  rw [le_div_iff₀ hδ]
  nlinarith [A.near_code hp hl hd hx hy]

end Axis
end
end PcpForPpad.Outer
