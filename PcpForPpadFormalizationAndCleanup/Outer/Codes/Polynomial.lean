import PcpForPpadFormalizationAndCleanup.Outer.Codes.Construction
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Budgets

namespace PcpForPpad.Outer
open Polynomial
noncomputable section

/-- The input to this polynomial is the circuit size. The numbers of
steps and of output labels are constants. The two large powers come
from the seed and matrix searches respectively.
Paper: `lem:outer-construction`.

[Final Version, Public construction and costs, p. 30](../../../paper/PCP-for-PPAD-final.pdf#page=30) -/
def setupPolynomial (k n m d v A B pad : ℕ) : Polynomial ℕ :=
  let _ := pairedFintype (OuterLabel k) n
  let labels := Fintype.card (Paired HLabel m) + Fintype.card (Paired (OuterLabel k) n)
  let c := d/16
  let M := C (12*2^(pad+2)) * X
  let h := M^9
  let U := C A * M^B
  let Q := U^4
  let cells := h*h + h + h*M
  let work := 16 * (M+1) * (cells+M+1) * (M+h+2)
  let primes := M^3 * (256*(M+1)*(M+1)^2+1) + (U+1)*(128*(U+1)*(U+1)^2+1)
  let field := U*(M+1)^2*(1024*(U+1)^2+1) +
    U*(U*(1024*(U+1)^2+1)+1) + U^2*(U^2*(65536*(U+1)^2+1)+1)
  let block := (M^4+M^2+1)^2 * (M+1) * 1024 * (M+1)^2 +
    h * (8*(h+1)*(M^4+1)+1) + M^96 * (96*h*M*(M+1)^2+1)
  let words := (cells+1) * (h+1) * 4096 * (M+1)^3 +
    C (labels*16*(m+n+1)*(k+1)) * work
  let form := Q^(8*c*d) * C (8*d.choose c+27) * C ((d+v+1)^4) * (Q+1)^6 * (work+1) * 65536
  let b := 65536*(Q+1)^2
  let rank := Q * (8*b*(Q+1+1)*Q^2 + 4*b*(Q+1)*(Q+1) + 1)
  primes + field + (3*block+words) + form + Q^(8*c*d) * (C (8*d.choose c+26) * rank + 1)

/-- Paper: `lem:outer-construction`.

[Final Version, Public construction and costs, p. 30](../../../paper/PCP-for-PPAD-final.pdf#page=30) -/
theorem setup_eval (k n m d v A B pad N : ℕ) :
    (setupPolynomial k n m d v A B pad).eval N =
      constructionBudget k n m d v A B (12*2^(pad+2)*N) := by
  simp only [setupPolynomial,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat,eval_C,
    constructionBudget,primeBudget,extensionBudget,walkBudget,blockBudget,wordCost,formation,
    Tables.charge,Tables.cells,Tables.width,rankBudget,rankCost]

/-- Space in bits for the tables, three block primes, three frequencies, the
two lists of generators, a root and two quadratic parameters, and the
eight scalar matrices. The fixed label orders are shared by all inputs.
Paper: `lem:outer-construction`.

[Final Version, Public construction and costs, p. 30](../../../paper/PCP-for-PPAD-final.pdf#page=30) -/
def publicBits (labels d A B r : ℕ) :=
  Tables.cells r (r^9) * Tables.width r (r^9) + 3*(r+1) + 3*r +
    labels * (r + r^9 + 2) + (8*(d/16)*d + 4) * ((A+r*B)*4+2)

/-- Paper: `lem:outer-construction`.

[Final Version, Public construction and costs, p. 30](../../../paper/PCP-for-PPAD-final.pdf#page=30) -/
theorem public_polylog (labels d A B C : ℕ) {N r : ℕ} (hN : 2 ≤ N) (hr : 2^r ≤ C*N) :
    publicBits labels d A B r ≤ publicBits labels d A B ((C+3)*bitBound N) := by
  have := logarithmic hN hr
  unfold publicBits Tables.cells Tables.width
  gcongr

/-- The order on the small group is embedded into the large group by
zero translation, so the same width works for both lists.
Paper: `lem:outer-construction`.

[Final Version, Public construction and costs, p. 30](../../../paper/PCP-for-PPAD-final.pdf#page=30) -/
theorem public_storage {r N A B C q : ℕ} (L : IndexGroup r) (d g h : ℕ)
    (hN : 2 ≤ N) (hr : 2^r ≤ C*N) (hq : q ≤ A*(2^r)^B) :
    let b := Nat.card L.Bit
    let u := Nat.card L.H
    Tables.cells b u * Tables.width b u +
      (bitBound L.a + bitBound L.b + bitBound L.c) + 3*b +
      (g * bitBound (Nat.card (Gamma L.perm)) + h * bitBound u) +
      (8*(d/16)*d + 4) * bitBound (q^4) ≤ publicBits (g+h) d A B ((C+3)*bitBound N) := by
  intro b u
  apply le_trans _ (public_polylog _ _ _ _ _ hN hr)
  have he : b = r := L.sizes.1
  have hh : u ≤ r^9 := L.sizes.2
  have ht : Tables.cells b u * Tables.width b u ≤ Tables.cells r (r^9) * Tables.width r (r^9) := by
    rw [he]; unfold Tables.cells Tables.width; gcongr
  have hs : bitBound L.a + bitBound L.b + bitBound L.c ≤ 3*(r+1) := by
    have := L.size
    have := bitBound_linear L.a
    have := bitBound_linear L.b
    have := bitBound_linear L.c
    omega
  have hu : bitBound u ≤ r+r^9+2 := (bitBound_linear _).trans (by omega)
  have hw : bitBound (q^4) ≤ (A+r*B)*4+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have := field_bits hq
    have : 0 < 2 ^ ((A+r*B)*4) := by positivity
    omega
  unfold publicBits
  rw [add_mul g h]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht hs)
    (Nat.mul_le_mul_left 3 he.le)) (Nat.add_le_add (Nat.mul_le_mul_left _ (generator_bits L))
      (Nat.mul_le_mul_left _ hu))) (Nat.mul_le_mul_left _ hw)

end
end PcpForPpad.Outer
