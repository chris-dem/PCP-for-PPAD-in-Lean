import PcpForPpadFormalizationAndCleanup.Outer.Codes.Slots
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Packed

namespace PcpForPpad.Outer
open Walk Finset
noncomputable section

variable {V D K : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  [Field K] [Fintype K] [DecidableEq K] {c r : ℕ}

omit [DecidableEq V] [DecidableEq D] [Fintype V] in
/-- Paper: `thm:outer-codes`. -/
theorem reserve [Nonempty V] [Nonempty D] (hc : c = Fintype.card D / 16) :
    ∃ par : Tag c ↪ D, Nonempty (Info (V := V) par) := by
  have hn := Fintype.card_pos (α := D)
  have he : Fintype.card (Tag c) < Fintype.card D := by
    simp [Tag]; omega
  obtain ⟨par⟩ := Function.Embedding.nonempty_of_card_le he.le
  have h : ¬Function.Surjective par :=
    fun h => he.not_ge (Fintype.card_le_of_surjective par h)
  obtain ⟨d,hd⟩ := not_forall.mp h
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨par,⟨⟨d,hd⟩,v⟩⟩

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

/-- Paper: `thm:outer-codes`. -/
theorem checking_family (P : Walk V D) (par : Tag c ↪ D)
    (a : V × D → Gamma L.perm) (e : Fin 3 → Bits L.Bit)
    (hs : 8*c*(Fintype.card D).choose c + 26*(4*c*Fintype.card V)*((2^r*r^9)*(r^9)^2)
      < Fintype.card K) :
    ∃ x : Variables c D → K, (∀ b, FullMinors (scalarMatrix x b)) ∧
      allSlots L.perm K e a P par x := by
  let Y := fun s => Gamma L.perm → Entry L.H s → K
  let order := (Fintype.equivFin (Variables c D → K)).symm
  obtain ⟨_,_,x,_,hm,h⟩ := choose_checks (origin P) par Y (slotTransport L.perm K e a)
    (bitBound (Fintype.card K)) order (slot_dimension L) hs
  exact ⟨x,hm,h⟩

/-- All input-dependent data for the packed code. One set of matrices works
for every tuple of slot types, including repeated slots.
Paper: `thm:outer-codes`. -/
def Prepared (P : Walk V D) (l : ℝ) (K : Type) [Field K] :=
  ∃ (a : V × D → Gamma L.perm) (par : Tag (Fintype.card D / 16) ↪ D),
    (cayley a).Contracts l ∧ Nonempty (Info (V := V) par) ∧
    ∀ e : Fin 3 → Bits L.Bit, ∃ x : Variables (Fintype.card D / 16) D → K,
      (∀ b, FullMinors (scalarMatrix x b)) ∧ allSlots L.perm K e a P par x

/-- Paper: `thm:outer-codes`. -/
theorem prepare [Nonempty V] [Nonempty D] (P : Walk V D) {l : ℝ}
    (a : V × D → Gamma L.perm) (ha : (cayley a).Contracts l)
    (hs : let n := Fintype.card D; let t := n/16
          8*t*n.choose t + 26*(4*t*Fintype.card V)*(2^r*r^9)*(r^9)^2 < Fintype.card K) :
    Prepared L P l K := by
  obtain ⟨par,hpar⟩ := reserve (V := V) (D := D) rfl
  refine ⟨a,par,ha,hpar,fun e => checking_family L P par a e ?_⟩
  simpa only [mul_assoc] using hs

/-- The order of quantifiers fixes the local walk, the agreement and
the outer degree before choosing the padding and before seeing any input.
Paper: `thm:outer-codes`. -/
theorem outer_family (hg : TernaryGoldbachEventually) (bg : BGElementaryGap)
    (hl : LinnikPowTwo) (mg : MGGNumericalRadius) :
    ∃ (p : OuterParams) (t s : ℕ) (_ : NeZero s) (C A B : ℕ), p.d₀ = 16^t ∧
      p.agreement = agreementConstant p.d₀ (delta p.l₀) ∧
      ((mgg s).half.power t).Contracts p.l₀ ∧
      Fintype.card (Torus s × BaseLabel t) = p.d₀ * s^2 ∧
      ∀ {n : ℕ} (I : EOLCircuitInstance n),
        let r := padded (tapeLog I) C
        ∃ (G : IndexGroup r) (q : ℕ) (_ : Fact q.Prime),
          (findBlocks r).ret = some (G.a,G.b,G.c) ∧
          4 * Macro.height I ≤ 2^r ∧ Nat.card (Gamma G.perm) ≤ 12 * 2^(C+2) * I.N * r^9 ∧
          (findPrime (2^r) (A*(2^r)^B)).ret = some q ∧ 2^r < q ∧ q ≤ A*(2^r)^B ∧
          (∃ i, findRoot q (2^r) = some i ∧
            IsPrimitiveRoot (algebraMap (ZMod q) (GaloisField q 4) i) (2^r)) ∧
          ∀ [DecidableEq G.Bit] [DecidableEq G.H],
            Prepared G ((mgg s).half.power t) p.spectral (GaloisField q 4) := by
  obtain ⟨p,t,s,hs,hp,he,hbase,hsize,walks⟩ := uniform bg mg
  let d := Fintype.card (BaseLabel t)
  let v := Fintype.card (Torus s)
  obtain ⟨R,hR⟩ := field_cutoff d (d/16) (4*(d/16)*v)
  obtain ⟨C,hC,layouts⟩ := layout hg R
  obtain ⟨A,B,primes⟩ := prime_search hl
  refine ⟨p,t,s,hs,C,A,B,hp,he,hbase,hsize,fun {n} I => ?_⟩
  let r := padded (tapeLog I) C
  have hr : R ≤ r := by unfold r padded; omega
  obtain ⟨G,hG,hlo,hhi⟩ := layouts I
  obtain ⟨_,q,hq,hprime,hmod,hm,hq'⟩ := primes r
  have fq : Fact q.Prime := ⟨hprime⟩
  obtain ⟨i,_,hi,_,hi'⟩ := root_search q (by positivity : 0 < 2^r) hm hmod
  refine ⟨G,q,fq,hG,hlo,hhi,hq,hm,hq',⟨i,hi,hi'⟩,fun [_] [_] => ?_⟩
  obtain ⟨a,ha,_⟩ := walks G
  classical
  let _ := Fintype.ofFinite (GaloisField q 4)
  apply prepare G _ a ha
  have hcard : Fintype.card (GaloisField q 4) = q^4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q 4 (by decide)]
  rw [hcard]
  exact hR r hr q hm

end
end PcpForPpad.Outer
