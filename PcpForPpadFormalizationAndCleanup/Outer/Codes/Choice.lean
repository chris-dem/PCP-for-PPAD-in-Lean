import PcpForPpadFormalizationAndCleanup.Outer.Codes.Search
import PcpForPpadFormalizationAndCleanup.Complexity.Bounds

namespace PcpForPpad.Outer
open Finset
noncomputable section

variable {c m : ℕ} {D V K : Type} [Field K] [DecidableEq V] [Fintype V]
  (labels : D → Bool → Equiv.Perm V) (par : Tag c ↪ D)
  [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]


/-- Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem tuple_budget {F σ K : Type} [Fintype F] [Fintype σ] [Fintype K] [Field K]
    [DecidableEq K] {m Q : ℕ} (size : F → ℕ)
    (test : ∀ i, (σ → K) → Matrix (Fin (size i)) (Fin (size i)) K)
    (order : Fin m ≃ (σ → K)) (h : ∃ x, ∀ f, Function.Injective (test f x).mulVec)
    (hd : (∑ i, size i) < Fintype.card K) (hq : Fintype.card K ≤ Q) :
    (chooseTuple size test (65536*(bitBound (Fintype.card K))^2) order).time ≤
      Q^Fintype.card σ * (Fintype.card F * rankCost (65536*(Q+1)^2) Q + 1) := by
  classical
  have hm : m = (Fintype.card K)^Fintype.card σ := by simpa using Fintype.card_congr order
  have hw := (bitBound_linear (Fintype.card K)).trans (Nat.add_le_add_right hq 1)
  apply (tuple_search size test _ order h).1.trans
  rw [hm]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left hq _)
  apply Nat.add_le_add_right
  apply le_trans (b := ∑ _ : F, rankCost (65536*(Q+1)^2) Q)
  · apply sum_le_sum
    intro i hi
    have := (single_le_sum (f := size) (fun _ _ => Nat.zero_le _) hi).trans (hd.le.trans hq)
    unfold rankCost
    gcongr
  · simp

/-- Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def checkRun (Y : Slot → Type) [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    [∀ i, FiniteDimensional K (Y i)]
    (T : Bool → ∀ i, Bool → D → V → Y i ≃ₗ[K] Y i)
    (basis : ∀ i, Module.Basis (Fin (Module.finrank K (Tag c × V → Y i))) K (Tag c × V → Y i))
    (order : Fin m ≃ (Variables c D → K)) :=
  let F := Minors c D ⊕ (Bool × Slot)
  let n : F → ℕ := Sum.elim (fun _ => c) (fun f => Module.finrank K (Tag c × V → Y f.2))
  let A : ∀ f : F, (Variables c D → K) →ₗ[K] Matrix (Fin (n f)) (Fin (n f)) K :=
    fun f => match f with
    | .inl b => minorFamily b
    | .inr i => scalarize (basis i.2) (parityFamily i.1 labels (T i.1 i.2) par)
  let test := fun f => fun x => A f x
  chooseTuple n test (65536*(bitBound (Fintype.card K))^2) order

/-- Auxiliary. -/
def rankBudget (c d Q : ℕ) :=
  Q^(8*c*d) * ((8 * d.choose c + 26) * rankCost (65536*(Q+1)^2) Q + 1)

/-- Specialize all eight matrices together. Each slot type has its own
entry dimension. The variables are shared by every repetition of a type.
Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem choose_checks (Y : Slot → Type) [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    [∀ i, FiniteDimensional K (Y i)]
    (T : Bool → ∀ i, Bool → D → V → Y i ≃ₗ[K] Y i)
    (basis : ∀ i, Module.Basis (Fin (Module.finrank K (Tag c × V → Y i))) K (Tag c × V → Y i))
    (order : Fin m ≃ (Variables c D → K))
    {N Q : ℕ} (hq : Fintype.card K ≤ Q)
    (hd : ∀ i, Module.finrank K (Y i) ≤ N)
    (hs : 8*c*(Fintype.card D).choose c + 26*(4*c*Fintype.card V)*N < Fintype.card K) :
    let choice := checkRun labels par Y T basis order
    choice.time ≤ rankBudget c (Fintype.card D) Q ∧
    ∃ x : Variables c D → K, choice.ret = some x ∧ (∀ b, FullMinors (scalarMatrix x b)) ∧
      ∀ a i, Function.Bijective (system a labels (T a i) par x).parity := by
  let F := Minors c D ⊕ (Bool × Slot)
  let n : F → ℕ := Sum.elim (fun _ => c) (fun f => Module.finrank K (Tag c × V → Y f.2))
  let A : ∀ f : F, (Variables c D → K) →ₗ[K] Matrix (Fin (n f)) (Fin (n f)) K :=
    fun f => match f with
    | .inl b => minorFamily b
    | .inr i => scalarize (basis i.2) (parityFamily i.1 labels (T i.1 i.2) par)
  let test := fun f => fun x => A f x

  have witness : ∀ f, ∃ x, Function.Injective (A f x).mulVec := by
    rintro (b|i)
    · exact minor_witness b
    · obtain ⟨x,hx⟩ := selector i.1 labels (T i.1 i.2) par
      exact ⟨x,(scalarize_iff _ _ _).mpr hx⟩
  have bound : (∑ f, Fintype.card (Fin (n f))) < Fintype.card K := by
    simp only [Fintype.card_fin,F,Fintype.sum_sum_type,n,Sum.elim_inl,Sum.elim_inr]
    refine lt_of_le_of_lt (add_le_add ?_ ?_) hs
    · simp [Minors,Fintype.card_finset_len]
      exact le_of_eq (by ring)
    · apply le_trans (b := ∑ _ : Bool × Slot, (4*c*Fintype.card V)*N)
      · apply sum_le_sum
        intro i _
        rw [Module.finrank_pi_fintype]
        simp only [sum_const,card_univ,smul_eq_mul,Fintype.card_prod,Tag,Fintype.card_bool,
          Fintype.card_fin]
        exact (Nat.mul_le_mul_left _ (hd _)).trans_eq (by ring)
      · simp [slot_count.1]; exact le_of_eq (by ring)
  have hex := simultaneous (T := fun f => Fin (n f)) A witness bound
  obtain ⟨_,x,he,hx⟩ := tuple_search n test (65536*(bitBound (Fintype.card K))^2) order hex
  refine ⟨?_,x,he,all_minors x (fun b => hx (.inl b)),fun b i =>
    (scalarize_iff (basis i) (parityFamily b labels (T b i) par) x).mp (hx (.inr (b,i)))⟩
  simp only [Fintype.card_fin] at bound
  apply (tuple_budget n test order hex bound hq).trans
  have hc : Fintype.card (Variables c D) = 8*c*Fintype.card D := by
    simp [Variables,Tag]; ring
  have hf : Fintype.card F = 8*(Fintype.card D).choose c + 26 := by
    simp [F,Minors,Fintype.card_finset_len,slot_count.1]
  rw [hc,hf]
  exact le_rfl

end
end PcpForPpad.Outer
