import PcpForPpadFormalizationAndCleanup.Outer.Codes.Enumeration

namespace PcpForPpad.Outer
open Cslib.Algorithms.Lean
noncomputable section

/-- Auxiliary. -/
def Listing.bool : Listing Bool :=
  ⟨2,⟨![false,true],fun b => if b then 1 else 0,
    by intro i; fin_cases i <;> rfl,by intro b; cases b <;> rfl⟩⟩

/-- A field with a fixed enumeration of its elements. A quadratic
extension is enumerated as ordered pairs in the preceding field.
Paper: `lem:outer-field`.

[Final Version, The evaluation field, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
structure FieldData where
  K : Type
  field : Field K
  dec : DecidableEq K
  listing : Listing K
  odd : ringChar K ≠ 2

attribute [instance] FieldData.field FieldData.dec
namespace FieldData

variable (F : FieldData)

/-- Auxiliary. -/
instance finiteField : Fintype F.K := Fintype.ofEquiv _ F.listing.get

/-- Auxiliary. -/
def test (B : ℕ) (x : F.K) : TimeM ℕ Bool :=
  ⟨decide (∀ y : F.K, x ≠ y*y), F.listing.size * (B+1)⟩

/-- Auxiliary. -/
def search (B : ℕ) := Charged.search (F.test B) (List.ofFn F.listing.get)

/-- Auxiliary. -/
def parameter (B : ℕ) := (F.search B).ret.getD 0

/-- Paper: `lem:outer-field`.

[Final Version, The evaluation field, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem search_spec (B : ℕ) :
    (F.search B).time ≤ F.listing.size * (F.listing.size*(B+1)+1) ∧
      ¬IsSquare (F.parameter B) := by
  obtain ⟨ht,hn,hs⟩ := Charged.search_spec (test := F.test B) (List.ofFn F.listing.get)
    (B := F.listing.size*(B+1)) (fun _ _ => le_rfl)
  rw [List.length_ofFn] at ht
  refine ⟨ht,?_⟩
  unfold parameter
  cases h : (F.search B).ret with
  | none =>
    obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare F.odd
    exact False.elim (hn.mp h x (List.mem_ofFn.mpr (F.listing.get.surjective x))
      (decide_eq_true fun y he => hx ⟨y,he⟩))
  | some x =>
    rintro ⟨y,hy⟩
    exact (of_decide_eq_true (hs x h).2) y hy

/-- Paper: `lem:outer-field`.

[Final Version, The evaluation field, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
def extend (F : FieldData) (B : ℕ) : FieldData := by
  let a := F.parameter B
  have ha : Fact (¬IsSquare a) := ⟨(F.search_spec B).2⟩
  let M := QuadraticAlgebra F.K a 0
  let l := F.listing.pair F.listing
  exact ⟨M,inferInstance,inferInstance,
    ⟨l.size,l.get.trans (QuadraticAlgebra.equivProd a 0).symm⟩,
    by rw [← Algebra.ringChar_eq F.K M]; exact F.odd⟩

variable (p : ℕ) [Fact p.Prime]

/-- Auxiliary. -/
def prime (hp : 2 < p) : FieldData :=
  ⟨ZMod p,inferInstance,inferInstance,Listing.residues p,
    by rw [ringChar.eq (ZMod p) p]; exact hp.ne'⟩

/-- Paper: `lem:outer-field`.

[Final Version, The evaluation field, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
def tower (hp : 2 < p) :=
  ((prime p hp).extend (1024*(bitBound p)^2)).extend (65536*(bitBound p)^2)

/-- Paper: `lem:outer-field`.

[Final Version, The evaluation field, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem order (hp : 2 < p) : (tower p hp).listing.size = p^4 := by
  change p*p*(p*p) = p^4
  ring

/-- The isomorphism identifies the pair representation with the abstract
field in the mathematical statements.
Paper: `lem:outer-field`.

[Final Version, The evaluation field, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
def presentation (hp : 2 < p) : (tower p hp).K ≃+* GaloisField p 4 := by
  let _ := Fintype.ofFinite (GaloisField p 4)
  apply FiniteField.ringEquivOfCardEq
  rw [← (tower p hp).listing.size_eq,order,← Nat.card_eq_fintype_card,
    GaloisField.card p 4 (by decide)]

/-- Auxiliary. -/
def quarticListing (hp : 2 < p) : Listing (GaloisField p 4) :=
  ⟨_,(tower p hp).listing.get.trans (presentation p hp).toEquiv⟩

end FieldData
end
end PcpForPpad.Outer
