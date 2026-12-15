import PcpForPpadFormalizationAndCleanup.Outer.Codes.Recovery

namespace PcpForPpad.Outer
open Walk
noncomputable section

variable {V D U K : Type} [Group V] [Field K]
  (g : D → V) (t : D → (U → K) ≃ₗ[K] (U → K)) (L : Bool → LocalCode D K)

/-- Auxiliary. -/
def columnAt (x : Grid V D U K) (j : D) : Packed V D (U → K) :=
  fun k s i => if low false s then x (s,k) i j else 0

variable [Fintype D]

/-- Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem column_exact (x : Grid V D U K)
    (h : (direction true (leftCayley g) t L).Valid x) (j : D) :
    (checkedAxis (leftCayley g) (fun i => (t i).toEquiv) L).Exact (columnAt x j) := by
  constructor
  · intro k s
    change (L (front s)).joint (fun i => columnAt x j k s i)
    by_cases hs : low false s
    · simp only [columnAt,hs,ite_true]
      exact (h (s,k)).1 j
    · intro u c _
      simp [columnAt,hs]
  · intro k s
    funext i
    have e := (congrFun ((h (s,k)).2 i) j).symm
    fin_cases s
    · exact e
    · exact map_zero (t i).symm
    · exact e
    · exact map_zero (t i)

variable [Fintype V] [Nonempty D] {l δ : ℝ}

/-- The two tables can have unrelated second axes. Comparing one whole
first-axis line already detects disagreement on its systematic data.
Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem compare_lines (hp : (cayley g).Contracts l) (hl : 0 ≤ l)
    (hd : ∀ b, Separated (L b).valid δ)
    (x y : Grid V D U K)
    (hx : (direction true (leftCayley g) t L).Valid x)
    (hy : (direction true (leftCayley g) t L).Valid y)
    (j j' i : D) (k : V) (he : x (0,k) i j ≠ y (0,k) i j') :
    (δ-l)/4 ≤ Axis.packedDistance (columnAt x j) (columnAt y j') := by
  have hn : columnAt x j ≠ columnAt y j' :=
    fun h => he (congrFun (congrFun (congrFun h k) 0) i)
  let ax := checkedAxis (leftCayley g) (fun i => (t i).toEquiv) L
  have ha (b) : Separated (ax.checks b) δ := joint_distance (hd b)
  exact (Axis.support_gap ax (left_contracts hp) hl ha
    (column_exact g t L x hx j) (column_exact g t L y hy j') hn).2

end
end PcpForPpad.Outer
