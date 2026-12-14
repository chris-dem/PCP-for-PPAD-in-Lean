import PcpForPpadFormalizationAndCleanup.Outer.Codes.Recovery

namespace PcpForPpad.Outer
open Cslib.Algorithms.Lean
noncomputable section

/-- Finite tables for the small factor and its action. The action table
records the source address of each output bit.
Paper: `lem:outer-group`. -/
structure Tables (I H : Type) where
  product : H → H → H
  inverse : H → H
  source : H → I → I

variable {I H : Type} [Group H] (ρ : H →* Equiv.Perm I)

/-- Auxiliary. -/
def smallTables : Tables I H := ⟨(· * ·),Inv.inv,fun u => ρ u⁻¹⟩

namespace Tables

/-- Auxiliary. -/
def cells (r h : ℕ) := h*h + h + h*r

/-- Auxiliary. -/
def width (r h : ℕ) := r+h+2

/-- Charge a scan of all three tables for each requested address and
include the bit-vector reads, writes and additions.
Paper: `lem:outer-group`. -/
def charge (r h : ℕ) := 16 * (r+1) * (cells r h + r+1) * width r h

variable (T : Tables I H) [Fintype I] [Fintype H]

/-- Auxiliary. -/
def multiply (a b : Bits I × H) : TimeM ℕ (Bits I × H) :=
  ⟨(fun i => a.1 i + b.1 (T.source a.2 i),T.product a.2 b.2),
    charge (Fintype.card I) (Fintype.card H)⟩

/-- Auxiliary. -/
def invert (a : Bits I × H) : TimeM ℕ (Bits I × H) :=
  let v := T.inverse a.2
  ⟨(fun i => -a.1 (T.source v i),v),charge (Fintype.card I) (Fintype.card H)⟩

/-- Auxiliary. -/
def convert (toBody : Bool) (a : Bits I × H) : TimeM ℕ (Bits I × H) :=
  let v := if toBody then T.inverse a.2 else a.2
  ⟨(fun i => a.1 (T.source v i),a.2),charge (Fintype.card I) (Fintype.card H)⟩

/-- Paper: `lem:outer-group`. -/
theorem operations (a b : Gamma ρ) :
    let T := smallTables ρ
    let x := standard ρ a
    let y := standard ρ b
    (T.multiply x y).ret = standard ρ (a*b) ∧ (T.invert x).ret = standard ρ a⁻¹ ∧
    (T.convert true x).ret = coords ρ a ∧ (T.convert false (coords ρ a)).ret = x := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change (shift ρ a.right (shift ρ a.right⁻¹ a.left.toAdd),a.right) = _
  rw [← shift_mul,mul_inv_cancel,shift_one]
  rfl

/-- Paper: `lem:outer-group`. -/
theorem budget {r : ℕ} (L : IndexGroup r) (x y : Bits L.Bit × L.H) (b : Bool) :
    let T := smallTables L.perm
    let B := charge r (r^9)
    (T.multiply x y).time ≤ B ∧ (T.invert x).time ≤ B ∧ (T.convert b x).time ≤ B ∧
    cells (Fintype.card L.Bit) (Fintype.card L.H) * width (Fintype.card L.Bit) (Fintype.card L.H)
      ≤ cells r (r^9) * width r (r^9) := by
  obtain ⟨hi,hh⟩ := L.sizes
  rw [Nat.card_eq_fintype_card] at hi hh
  have hc : charge (Fintype.card L.Bit) (Fintype.card L.H) ≤ charge r (r^9) := by
    rw [hi]
    unfold charge cells width
    gcongr
  refine ⟨hc,hc,hc,?_⟩
  rw [hi]
  unfold cells width
  gcongr

end Tables


variable {K U D C : Type} [Fintype K] [Fintype U] [Fintype D] [Fintype C]

/-- Fixed width of a packed data symbol including control and zero padding.
Paper: `lem:outer-testing`. -/
theorem symbol_bits {b n : ℕ} (h : Fintype.card K ≤ 2^b)
    (e : ((Part → D → D → U → K) × (C → Bool)) ≃ Fin n) (pad : ℕ) (x) :
    (wire e pad x).length ≤ 4*(Fintype.card D)^2*Fintype.card U*b + Fintype.card C + 2 + pad := by
  classical
  rw [wire_length]
  apply Nat.add_le_add_right
  apply Nat.clog_le_of_le_pow
  have hn := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Part,Fintype.card_fin] at hn
  let l := 4*(Fintype.card D)^2*Fintype.card U*b + Fintype.card C
  have hi : n ≤ 2^l := by
    rw [← hn]
    apply le_trans (b := ((((2^b)^Fintype.card U)^Fintype.card D)^Fintype.card D)^4 *
      2^Fintype.card C)
    · gcongr
    simp only [← pow_mul,← pow_add]
    exact le_of_eq (by unfold l; congr 1; ring)
  change n+2 ≤ 2^(l+2)
  rw [pow_add]
  have : 0 < 2^l := by positivity
  omega

/-- The order bound also limits the width of one public generator.
Paper: `lem:outer-group`. -/
theorem generator_bits {r : ℕ} (L : IndexGroup r) :
    bitBound (Nat.card (Gamma L.perm)) ≤ r + r^9 + 2 := by
  apply Nat.clog_le_of_le_pow
  have hn := L.order.2.trans (Nat.mul_le_mul_left (2^r) (Nat.lt_two_pow_self (n := r^9)).le)
  rw [← pow_add] at hn
  rw [pow_add]
  have : 0 < 2^(r+r^9) := by positivity
  omega

end
end PcpForPpad.Outer
