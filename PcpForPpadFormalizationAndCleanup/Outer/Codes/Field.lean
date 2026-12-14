import PcpForPpadFormalizationAndCleanup.Outer.Codes.Padding

namespace PcpForPpad.Outer
open Cslib.Algorithms.Lean

/-- Auxiliary. -/
def primeTest (m M x : ℕ) : TimeM ℕ Bool :=
  ⟨decide (x.Prime ∧ x % m = 1 % m ∧ m < x), 128 * (M+1) * (bitBound M)^2⟩

/-- Paper: `lem:outer-field`.

[Final Version, The evaluation field, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
def findPrime (m M : ℕ) := Charged.search (primeTest m M) (List.range (M+1))

/-- Paper: `lem:outer-field`.

[Final Version, The evaluation field, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem prime_search (hl : LinnikPowTwo) :
    ∃ C L : ℕ, ∀ r : ℕ, let m := 2^r; let M := C*m^L
    (findPrime m M).time ≤ (M+1)*(128*(M+1)*(bitBound M)^2+1) ∧
    ∃ p, (findPrime m M).ret = some p ∧ p.Prime ∧ p ≡ 1 [MOD m] ∧ m < p ∧ p ≤ M := by
  obtain ⟨C,L,h⟩ := hl
  refine ⟨C,L,fun r => ?_⟩
  let m := 2^r
  let M := C*m^L
  obtain ⟨p,hp,he,hlo,hhi⟩ := h r
  obtain ⟨ht,hn,hs⟩ := Charged.search_spec (test := primeTest m M) (List.range (M+1))
    (B := 128*(M+1)*(bitBound M)^2) (fun _ _ => le_rfl)
  rw [List.length_range] at ht
  refine ⟨ht,?_⟩
  cases e : (findPrime m M).ret with
  | none =>
    exact False.elim (hn.mp e p (List.mem_range.mpr (Nat.lt_succ_iff.mpr hhi))
      (decide_eq_true ⟨hp,he,hlo⟩))
  | some q =>
    obtain ⟨hq,hq'⟩ := hs q e
    have hh := of_decide_eq_true hq'
    exact ⟨q,rfl,hh.1,hh.2.1,hh.2.2,Nat.le_of_lt_succ (List.mem_range.mp hq)⟩

variable (p : ℕ) [Fact p.Prime]

/-- Auxiliary. -/
def testRoot (m i : ℕ) : Bool :=
  decide ((i : ZMod p)^m = 1 ∧ ∀ j : Fin m, 0 < j.val → (i : ZMod p)^j.val ≠ 1)

/-- Auxiliary. -/
def findRoot (m : ℕ) := (List.range p).find? (testRoot p m)

lemma root_iff {m : ℕ} (hm : 0 < m) (i : ℕ) :
    testRoot p m i ↔ IsPrimitiveRoot (i : ZMod p) m := by
  rw [testRoot,decide_eq_true_eq,IsPrimitiveRoot.iff hm]
  exact and_congr_right fun _ => ⟨fun h j hj hj' => h ⟨j,hj'⟩ hj,
    fun h j hj => h _ hj j.isLt⟩

/-- Paper: `lem:outer-field`.

[Final Version, The evaluation field, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem root_search {m : ℕ} (hm : 0 < m) (hp : m < p) (h : p ≡ 1 [MOD m]) :
    ∃ i < p, findRoot p m = some i ∧ IsPrimitiveRoot (i : ZMod p) m ∧
      IsPrimitiveRoot (algebraMap (ZMod p) (GaloisField p 4) i) m := by
  obtain ⟨z,hz⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := (ZMod p)ˣ)).mp inferInstance
  rw [Nat.card_units,Nat.card_zmod] at hz
  have hd : m ∣ orderOf z := hz.symm ▸ (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp h.symm
  let a := z^(orderOf z / m)
  have ho : orderOf a = m := orderOf_pow_orderOf_div (by omega) hd
  have ha : IsPrimitiveRoot a.val m :=
    IsPrimitiveRoot.coe_units_iff.mpr (ho ▸ IsPrimitiveRoot.orderOf a)
  cases e : findRoot p m with
  | none =>
    exact False.elim (List.find?_eq_none.mp e a.val.val
      (List.mem_range.mpr (ZMod.val_lt _)) ((root_iff p hm _).mpr (by simpa using ha)))
  | some i =>
    have hi := (root_iff p hm i).mp (List.find?_some e)
    exact ⟨i,List.mem_range.mp (List.mem_of_find?_eq_some e),rfl,hi,
      hi.map_of_injective (algebraMap (ZMod p) (GaloisField p 4)).injective⟩

/-- Paper: `lem:outer-field`.

[Final Version, The evaluation field, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem quartic (m : ℕ) (h : m < p) :
    Module.finrank (ZMod p) (GaloisField p 4) = 4 ∧
    Nat.card (GaloisField p 4) = p^4 ∧ m^3 < Nat.card (GaloisField p 4) := by
  rw [GaloisField.card p 4 (by decide)]
  exact ⟨GaloisField.finrank p (by decide),rfl,
    (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)).trans_le
      (Nat.pow_le_pow_right (by omega) (by decide))⟩

end PcpForPpad.Outer
