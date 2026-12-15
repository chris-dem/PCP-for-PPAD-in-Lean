import PcpForPpadFormalizationAndCleanup.Outer.Codes.Slots
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Orders
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Presentation

namespace PcpForPpad.Outer
open Walk Finset Cslib.Algorithms.Lean
noncomputable section

variable {V D K : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  [Field K] [Fintype K] [DecidableEq K] {c r : ℕ}

/-- Auxiliary. -/
def reserved (o : Listing D) : Tag (Fintype.card D / 16) ↪ D :=
  Listing.first (Listing.tagOrder _) o (by
    rw [Listing.size_eq,Listing.size_eq]
    simp [Tag]; omega)

omit [DecidableEq V] [DecidableEq D] [Fintype V] in
/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem reserve [Nonempty V] [Nonempty D] (o : Listing D) :
    Nonempty (Info (V := V) (reserved o)) := by
  let c := Fintype.card D / 16
  have hn := Fintype.card_pos (α := D)
  have he : Fintype.card (Tag c) < Fintype.card D := by
    simp [Tag,c]; omega
  let par := reserved o
  have h : ¬Function.Surjective par :=
    fun h => he.not_ge (Fintype.card_le_of_surjective par h)
  obtain ⟨d,hd⟩ := not_forall.mp h
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨⟨d,hd⟩,v⟩

variable (L : IndexGroup r) [DecidableEq L.Bit] [DecidableEq L.H]

omit [Fintype K] [DecidableEq K] [DecidableEq L.H] in
lemma slot_dimension (s : Slot) :
    Module.finrank K (Gamma L.perm → Entry L.H s → K) ≤ (2^r*r^9)*(r^9)^2 := by
  have hg := L.order.2
  have hh := L.sizes.2
  rw [Nat.card_eq_fintype_card] at hg hh
  simp only [Module.finrank_pi_fintype,sum_const,card_univ,smul_eq_mul,Module.finrank_self,mul_one]
  refine Nat.mul_le_mul hg ?_
  cases s
  · change Fintype.card Unit ≤ _
    have := Fintype.card_pos (α := L.H)
    rw [Fintype.card_unit]
    exact Nat.one_le_pow _ _ (by omega)
  · change Fintype.card (L.H × L.H) ≤ _
    rw [Fintype.card_prod,pow_two]
    exact Nat.mul_le_mul hh hh

/-- Auxiliary. -/
def entries (s : Slot) : Listing (Entry L.H s) := match s with
    | none => ⟨1,⟨fun _ => (),fun _ => 0,by intro i; exact Subsingleton.elim _ _,fun _ => rfl⟩⟩
    | some _ => (Listing.smallGroup L).pair (Listing.smallGroup L)

variable (v : Listing V) (o : Listing D) (k : Listing K) (P : Walk V D)
  (par : Tag c ↪ D) (a : V × D → Gamma L.perm) (e : Fin 3 → Bits L.Bit)

/-- Auxiliary. -/
def matrixRun :=
  let order := ((Listing.bool.pair ((Listing.tagOrder c).pair o)).maps k).get
  let bases := fun s => Listing.basis K ((Listing.tagOrder c).pair v) (Listing.sites L) (entries L s)
  checkRun (origin P) par (fun s => Gamma L.perm → Entry L.H s → K)
    (slotTransport L.perm K e a) bases order

/-- Count a dense pass over the site and coordinate orders, and over
each scalarized matrix on every candidate. Q bounds both the field size
and the sum of tested dimensions. R bounds the bit length of the tape index.
Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def formation (c d v R Q : ℕ) :=
  Q^(8*c*d) * (8*d.choose c+27) * (d+v+1)^4 * (Q+1)^6 *
    (Tables.charge R (R^9)+1) * 65536

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem checking_family {Q : ℕ} (hq : Fintype.card K ≤ Q)
    (hs : 8*c*(Fintype.card D).choose c + 26*(4*c*Fintype.card V)*((2^r*r^9)*(r^9)^2)
      < Fintype.card K) :
    let run := matrixRun L v o k P par a e
    run.time ≤ rankBudget c (Fintype.card D) Q ∧
    ∃ x : Variables c D → K, run.ret = some x ∧ (∀ b, FullMinors (scalarMatrix x b)) ∧
      allSlots L.perm K e a P par x := by
  let order := ((Listing.bool.pair ((Listing.tagOrder c).pair o)).maps k).get
  let bases := fun s => Listing.basis K ((Listing.tagOrder c).pair v) (Listing.sites L) (entries L s)
  exact choose_checks (origin P) par (fun s => Gamma L.perm → Entry L.H s → K)
    (slotTransport L.perm K e a) bases order hq (slot_dimension L) hs

end
end PcpForPpad.Outer
