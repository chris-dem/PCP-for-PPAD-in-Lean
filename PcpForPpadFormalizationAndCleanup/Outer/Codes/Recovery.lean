import PcpForPpadFormalizationAndCleanup.Outer.Codes.Family
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Control

namespace PcpForPpad.Outer
open Walk Finset
noncomputable section

variable {G D K U C : Type} [Group G] [Field K]
  (g : D → G) (T : Bool → D → (U → K) ≃ₗ[K] (U → K)) (L : Bool → Bool → LocalCode D K)
  (ht : ∀ i j, Function.Commute (T true i) (T false j))

/-- Auxiliary. -/
def rowTwist (t : D → (U → K) ≃ₗ[K] (U → K)) (i : D) : Equiv.Perm (D × U → K) where
  toFun x p := t i (fun u => x (p.1,u)) p.2
  invFun x p := (t i).symm (fun u => x (p.1,u)) p.2
  left_inv x := funext fun p => congrFun ((t i).symm_apply_apply (fun u => x (p.1,u))) p.2
  right_inv x := funext fun p => congrFun ((t i).apply_symm_apply (fun u => x (p.1,u))) p.2

/-- Auxiliary. -/
def rowsOf (z : Grid G D U K) : Packed G D (D × U → K) :=
  fun k s i p => z (s,k) i p.1 p.2

variable [Fintype D]

/-- Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem exact_rows (z : Grid G D U K) (hz : (cayleySquare g T L ht).Exact z) :
    (checkedAxis (leftCayley g) (rowTwist (T true)) (L true)).Exact (rowsOf z) := by
  have ha := (Square.directions _ hz).1
  constructor
  · intro k s p
    exact (ha (s,k)).1 p.1 p.2
  · intro k s
    funext i ⟨j,u⟩
    have e := (congrFun (congrFun ((ha (s,k)).2 i) j) u).symm
    fin_cases s <;> exact e

variable [Fintype G] [Nonempty D] [DecidableEq K] [Fintype U]
  {n : ℕ} (e : Fin n ≃ D) (B : ℕ)

/-- Apply the synchronous algorithm to packed matrix rows including a
repeated string of control bits, allowing arbitrary malformed input.
Paper: `lem:outer-correction`, `lem:outer-uncertainty`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28)
[Final Version, Uncertainty shrinkage, p. 4](../../../paper/PCP-for-PPAD-final.pdf#page=4) -/
theorem recover_grid {l δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (hl : 0 ≤ l)
    (hb : l ≤ δ/16) (hp : (cayley g).Contracts l)
    (hL : ∀ b, Separated (L true b).valid δ)
    (z : Grid G D U K) (hz : (cayleySquare g T L ht).Exact z) (ctrl : C → Bool)
    (S : Set G) (hs : density S < δ/4) (x : G → Symbol D (D × U) C K)
    (hx : agrees S x (canonical (rowsOf z) ctrl)) :
    (step (leftCayley g)
      (correct (rowTwist (T true)) (L true) e B ⌈δ/2 * Fintype.card D⌉₊))^[rounds G] x =
        canonical (rowsOf z) ctrl :=
  recover _ _ _ e B hd hu hL (left_contracts hp) hl hb (exact_rows g T L ht z hz) ctrl S hs x hx

/-- Auxiliary. -/
def solveCharge (n B r : ℕ) :=
  8*B*(r+n+1)*n^2 + 4*B*(r+n)*(n+1)

/-- Auxiliary. -/
def decodeCharge (n B r u : ℕ) :=
  2^n * (u * solveCharge n B r + (u+1)*(n+1)*(r+1)*(B+1)*8 + 1)

omit [Fintype D] [Nonempty D] [Fintype G] in
/-- Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem component_cost (M : LocalCode D K) (k : ℕ) (x : D → U → K) :
    (∑ T ∈ (LocalCode.retained n k).toFinset, ∑ i : U,
      (Charged.solve B (M.equations e T (fun j => x j i))).time) ≤
      decodeCharge n B M.checks.length (Fintype.card U) := by
  have h := (M.solve_budget e B k 0).1
  apply le_trans (sum_le_sum (s := (LocalCode.retained n k).toFinset) (fun T ht =>
    sum_le_sum (s := univ) (fun i _ =>
      (M.solve_budget e B k (fun j => x j i)).2 T (List.mem_toFinset.mp ht))))
  simp only [sum_const,card_univ,smul_eq_mul]
  apply Nat.mul_le_mul ((List.toFinset_card_le _).trans h)
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

end
end PcpForPpad.Outer
