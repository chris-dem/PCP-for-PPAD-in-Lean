import PcpForPpadFormalizationAndCleanup.Outer.Codes.Parity

namespace PcpForPpad.Outer
open Charged Finset
open Cslib.Algorithms.Lean
open scoped Matrix

variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

/-- Auxiliary. -/
def kernelRows (A : Matrix (Fin n) (Fin n) K) (j : Fin n) : List (Row K n) :=
  (List.ofFn fun i => (A i,0)) ++ [(fun i => if j = i then 1 else 0,1)]

omit [DecidableEq K] in
lemma kernel_iff (A : Matrix (Fin n) (Fin n) K) (j : Fin n) (v : Fin n → K) :
    solves (kernelRows A j) v ↔ A *ᵥ v = 0 ∧ v j = 1 := by
  simp only [solves,kernelRows,List.forall_mem_append,List.mem_ofFn,
    forall_exists_index,List.mem_singleton,Charged.residual,sub_eq_zero]
  constructor
  · intro h
    exact ⟨funext fun i => h.1 _ i rfl,by simpa [ite_mul] using h.2 _ rfl⟩
  · rintro ⟨h,hj⟩
    constructor
    · rintro _ i rfl
      exact congrFun h i
    · rintro _ rfl
      simp [ite_mul,hj]

/-- Auxiliary. -/
def rankTest (B : ℕ) (A : Matrix (Fin n) (Fin n) K) : Bool :=
  decide (∀ j, (solve B (kernelRows A j)).ret.isSome = false)

/-- Test for a nonzero kernel vector by fixing each coordinate in turn to one.
Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem rank_iff (B : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    rankTest B A ↔ Function.Injective A.mulVec := by
  rw [rankTest,decide_eq_true_eq]
  constructor
  · intro h x y he
    by_contra hn
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    have hz : A *ᵥ (x-y) = 0 := by rw [Matrix.mulVec_sub,he,sub_self]
    have hs := (solve_spec B (kernelRows A j)).1.mpr
      ⟨(x j - y j)⁻¹ • (x-y), (kernel_iff ..).mpr ⟨by rw [Matrix.mulVec_smul,hz,smul_zero],
        by simp [sub_ne_zero.mpr hj]⟩⟩
    exact Bool.false_ne_true ((h j).symm.trans hs)
  · intro hi j
    apply Bool.eq_false_iff.mpr
    intro hs
    obtain ⟨v,hv⟩ := (solve_spec B (kernelRows A j)).1.mp hs
    obtain ⟨he,hj⟩ := (kernel_iff ..).mp hv
    have : v = 0 := hi (by rw [he,Matrix.mulVec_zero])
    simp [this] at hj

/-- Auxiliary. -/
def rankCost (B n : ℕ) := n * (8*B*(n+1+1)*n^2 + 4*B*(n+1)*(n+1) + 1)

/-- Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem rank_budget (B : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    (∑ j, ((solve B (kernelRows A j)).time + 1)) ≤ rankCost B n := by
  apply le_trans (sum_le_sum (s := univ) (fun j _ =>
    Nat.add_le_add_right (solve_spec B (kernelRows A j)).2.2 1))
  simp [kernelRows,rankCost]

variable {σ F : Type} [Fintype F] {m : ℕ} (size : F → ℕ)
  (test : ∀ i, (σ → K) → Matrix (Fin (size i)) (Fin (size i)) K)

/-- Auxiliary. -/
def allRanks (B : ℕ) (x : σ → K) : TimeM ℕ Bool :=
  ⟨decide (∀ f, rankTest B (test f x) = true), ∑ f, rankCost B (size f)⟩

/-- The order of the field tuples is explicit, shared by every run.
Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def chooseTuple (B : ℕ) (order : Fin m ≃ (σ → K)) :=
  search (allRanks size test B) (List.ofFn order)

/-- Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem tuple_search (B : ℕ) (order : Fin m ≃ (σ → K))
    (h : ∃ x, ∀ f, Function.Injective (test f x).mulVec) :
    (chooseTuple size test B order).time ≤ m * ((∑ f, rankCost B (size f)) + 1) ∧
    ∃ x, (chooseTuple size test B order).ret = some x ∧
      ∀ f, Function.Injective (test f x).mulVec := by
  obtain ⟨ht,hn,hv⟩ := search_spec (test := allRanks size test B) (List.ofFn order)
    (B := ∑ f, rankCost B (size f)) (fun _ _ => le_rfl)
  rw [List.length_ofFn] at ht
  refine ⟨ht,?_⟩
  cases e : (chooseTuple size test B order).ret with
  | none =>
    obtain ⟨x,hx⟩ := h
    exact False.elim (hn.mp e x (List.mem_ofFn.mpr (order.surjective x))
      (decide_eq_true (fun f => (rank_iff _ _).mpr (hx f))))
  | some x =>
    exact ⟨x,rfl,fun f => (rank_iff _ _).mp ((of_decide_eq_true (hv x e).2) f)⟩

end PcpForPpad.Outer
