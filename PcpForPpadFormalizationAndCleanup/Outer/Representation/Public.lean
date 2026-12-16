import PcpForPpadFormalizationAndCleanup.Outer.Representation.SquareCore
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Constructor

namespace PcpForPpad.Outer.Evolution
open Walk
open scoped Classical
noncomputable section

/-- Auxiliary. -/
def scalarPair (_ : Bool) : Slot := none

/-- Auxiliary. -/
def pairOrder (H : Type) : Listing (Bundle H scalarPair) :=
  ⟨_,Listing.bool.get.trans
    { toFun := fun b => ⟨b,()⟩
      invFun := Sigma.fst
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨b,⟨⟩⟩; rfl }⟩

/-- Auxiliary. -/
def checkRows (s t : ℕ) [NeZero s] :=
  let a := Fintype.card (BaseLabel t) / 16
  Fintype.card (Torus s) * (a+a)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Use two ordinary scalar slots of the same public family. The projection
and recovery interface needs only the systematic data and the control.
Paper: `lem:outer-install`.

[Final Version, Decoder contracts, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem public_core {n r s t A B M : ℕ} [NeZero s] (I : EOLCircuitInstance n)
    (a : Header r) (p : OuterParams)
    (out : Public (Torus s) (BaseLabel t) (Gamma a.L.perm) (GaloisField a.q 4))
    (f : Fin 3 → Bits a.L.Bit)
    (valid : Public.Valid a.L ((mgg s).half.power t) p.spectral f out)
    (hd : Fintype.card (BaseLabel t) = p.d₀)
    (hc : p.agreement = agreementConstant p.d₀ (delta p.l₀))
    (hp : ((mgg s).half.power t).Contracts p.l₀)
    (hfit : 4*Macro.height I ≤ 2^r) (hr : 2^r ≤ M*I.N) (hq : a.q ≤ A*(2^r)^B)
    (J L : ℕ) (hL : 1 < L) :
    let q := Fintype.card (Torus s × BaseLabel t)
    let base := baseSize q A B M J
    let cost := recoveryPoly q (checkRows s t) A B M J base L
    ∃ z : Core I, z.d = J*r ∧ z.lastSite+1 = Nat.card (Gamma a.L.perm) ∧
      Delivered I z q base L (M*(M+3)^9*(1+base)^L) (delta p.l₀) cost := by
  let _ := Fintype.ofFinite (GaloisField a.q 4)
  have he := valid.codes (p := p) hp hd hc scalarPair
  have hn : 1 ≤ r := by have := a.L.size; omega
  have hf : Macro.bits I ≤ Fintype.card (Gamma a.L.perm)*2 := by
    have hw : Nat.clog 2 (4*Macro.height I) ≤ 4*Macro.height I :=
      Nat.clog_le_of_le_pow (4*Macro.height I).lt_two_pow_self.le
    have hh := (Macro.label_size I).1
    have h : 2^r ≤ Nat.card (Gamma a.L.perm) := by
      rw [a.L.order.1]
      exact Nat.le_mul_of_pos_right _ Nat.card_pos
    rw [Nat.card_eq_fintype_card] at h
    omega
  have hK : Fintype.card (GaloisField a.q 4) ≤ 2^((A+r*B)*4) := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card a.q 4 (by decide)]
    exact field_bits hq
  have ht : Fintype.card (Bundle a.L.H scalarPair) = 2 := (pairOrder a.L.H).size_eq.symm
  have hb : 0 < delta p.l₀ ∧ delta p.l₀ ≤ 1 := by
    unfold delta
    constructor <;> linarith [p.base.1,p.base.2]
  obtain ⟨i⟩ := valid.2.1
  rw [Nat.card_eq_fintype_card]
  exact square_core I out.labels _ _ out.par out.checks _ he p.target.1.le
    (le_min_iff.mp p.target.2).2 hb.1 hb.2 i (Listing.sites a.L)
    ((Listing.torus s).pair (Listing.baseOrder t)) (pairOrder a.L.H)
    (FieldData.quarticListing a.q a.large) ht hf hr hn
    (by rw [← Nat.card_eq_fintype_card]; exact a.L.order.2) hK J L hL

set_option maxHeartbeats 1000000 in
/-- The constants, including the radius and recovery polynomial, precede the
input. The witness implements both assembly contracts for any downstream
ports and circuit. The local tester and proposal circuits are separate.
Paper: `thm:outer-rep`.

[Final Version, Outer representation, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem uniform_core (hg : TernaryGoldbachEventually) (bg : BGElementaryGap)
    (hl : LinnikPowTwo) (mg : MGGNumericalRadius) (J L : ℕ) (hL : 1 < L) :
    ∃ (q base C : ℕ) (δ : ℝ) (cost : Polynomial ℕ), 0 < δ ∧
      ∀ {n : ℕ} (I : EOLCircuitInstance n), ∃ z : Core I,
        Delivered I z q base L C δ cost ∧ ∃ r : ℕ, z.d = J*r ∧ 4*Macro.height I ≤ 2^r := by
  obtain ⟨p,t,s,hs,k,j,m,e,pad,A,B,hd,hc,hp,_,family⟩ := construction hg bg hl mg
  let M := 12 * 2^(pad+2)
  let q := Fintype.card (Torus s × BaseLabel t)
  let base := baseSize q A B M J
  refine ⟨q,base,M*(M+3)^9*(1+base)^L,delta p.l₀,
    recoveryPoly q (checkRows s t) A B M J base L,by unfold delta; linarith [p.base.2],?_⟩
  intro n I
  let x : Request pad := ⟨n,I,fun _ => 0⟩
  obtain ⟨a,out,_,hf,hr,_,hq,_,hv⟩ := family x
  obtain ⟨z,hz,_,hc⟩ := public_core I a p out (x.bits a.L) hv hd hc hp hf hr hq J L hL
  exact ⟨z,hc,x.width,hz,hf⟩

end
end PcpForPpad.Outer.Evolution
