import PcpForPpadFormalizationAndCleanup.Outer.Codes.Recovery
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Tables

namespace PcpForPpad.Outer
open Cslib.Algorithms.Lean
noncomputable section

variable {K U D C : Type} [Fintype K] [Fintype U] [Fintype D] [Fintype C]

/-- Fixed width of a packed data symbol including control and zero padding.
Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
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
Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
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
