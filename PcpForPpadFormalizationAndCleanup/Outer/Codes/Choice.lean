import PcpForPpadFormalizationAndCleanup.Outer.Codes.Search

namespace PcpForPpad.Outer
open Finset
noncomputable section

variable {c m : ℕ} {D V K : Type} [Field K] [DecidableEq V] [Fintype V]
  (labels : D → Bool → Equiv.Perm V) (par : Tag c ↪ D)
  [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]


/-- Specialize all eight matrices together. Each slot type has its own
entry dimension. The variables are shared by every repetition of a type.
Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem choose_checks (Y : Slot → Type) [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    [∀ i, FiniteDimensional K (Y i)]
    (T : Bool → ∀ i, Bool → D → V → Y i ≃ₗ[K] Y i) {N : ℕ}
    (B : ℕ) (order : Fin m ≃ (Variables c D → K))
    (hd : ∀ i, Module.finrank K (Y i) ≤ N)
    (hs : 8*c*(Fintype.card D).choose c + 26*(4*c*Fintype.card V)*N < Fintype.card K) :
  let F := Minors c D ⊕ (Bool × Slot)
  let n : F → ℕ := Sum.elim (fun _ => c) (fun f => Module.finrank K (Tag c × V → Y f.2))
  let A : ∀ f : F, (Variables c D → K) →ₗ[K] Matrix (Fin (n f)) (Fin (n f)) K :=
    fun f => match f with
    | .inl b => minorFamily b
    | .inr i => scalarize (parityFamily i.1 labels (T i.1 i.2) par)
    let test := fun f => fun x => A f x
    let choice := chooseTuple n test B order
    m = (Fintype.card K)^(8*c*Fintype.card D) ∧
    choice.time ≤ m * ((∑ f, rankCost B (n f)) + 1) ∧
    ∃ x : Variables c D → K, choice.ret = some x ∧ (∀ b, FullMinors (scalarMatrix x b)) ∧
      ∀ a i, Function.Bijective (system a labels (T a i) par x).parity := by
  intro F n A test choice
  have witness : ∀ f, ∃ x, Function.Injective (A f x).mulVec := by
    rintro (b|i)
    · exact minor_witness b
    · obtain ⟨x,hx⟩ := selector i.1 labels (T i.1 i.2) par
      exact ⟨x,(scalarize_iff _ _).mpr hx⟩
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
  obtain ⟨ht,x,he,hx⟩ := tuple_search n test B order hex
  refine ⟨?_,ht,x,he,all_minors x (fun b => hx (.inl b)),fun b i =>
    (scalarize_iff (parityFamily b labels (T b i) par) x).mp (hx (.inr (b,i)))⟩

  have eq := Fintype.card_congr order
  simp only [Fintype.card_fin,Fintype.card_fun,Variables,Tag,Fintype.card_prod,
    Fintype.card_bool] at eq
  rw [eq]
  congr 1
  ring

end
end PcpForPpad.Outer
