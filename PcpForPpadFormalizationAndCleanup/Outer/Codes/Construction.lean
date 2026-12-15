import PcpForPpadFormalizationAndCleanup.Outer.Codes.Matrices
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Setup

namespace PcpForPpad.Outer
open Walk Cslib.Algorithms.Lean
noncomputable section

/-- All input-dependent data after the block and field primes have
been read from the two searches.
Paper: `lem:outer-construction`.

[Final Version, Public construction and costs, p. 30](../../../paper/PCP-for-PPAD-final.pdf#page=30) -/
structure Public (V D G K : Type) [Fintype D] where
  root : Option ℕ
  labels : V × D → G
  par : Tag (Fintype.card D / 16) ↪ D
  checks : Variables (Fintype.card D / 16) D → K

/-- Polynomial in M, with all exponents fixed before reading the input.
Paper: `lem:outer-construction`.

[Final Version, Public construction and costs, p. 30](../../../paper/PCP-for-PPAD-final.pdf#page=30) -/
def constructionBudget (k n m d v A B M : ℕ) :=
  let U := A*M^B
  primeBudget M U + extensionBudget M U + walkBudget k n m M +
    formation (d/16) d v M (U^4) + rankBudget (d/16) d (U^4)

variable {s t k n r : ℕ} [NeZero s] (e : Repetition s t k n)
  (m A B : ℕ) (L : IndexGroup r) [DecidableEq L.Bit] [DecidableEq L.H]
  (q : ℕ) [Fact q.Prime] (hq : 2 < q) (f : Fin 3 → Bits L.Bit)

open scoped Classical

/-- The two prime searches determine the dependent types of the output.
The cost includes these searches once, then the field, both generator
lists, the coordinate orders and the simultaneous search.
Paper: `lem:outer-construction`.

[Final Version, Public construction and costs, p. 30](../../../paper/PCP-for-PPAD-final.pdf#page=30) -/
def publicRun :
    TimeM ℕ (Public (Torus s) (BaseLabel t) (Gamma L.perm) (GaloisField q 4)) :=
  let _ := Fintype.ofFinite (GaloisField q 4)
  let d := Fintype.card (BaseLabel t)
  let v := Fintype.card (Torus s)
  let field := extensionRun q hq (2^r)
  let a := repeatLabels e m L
  let o := Listing.baseOrder t
  let par := reserved o
  let check := matrixRun L (Listing.torus s) o field.ret.2 ((mgg s).half.power t) par a f
  ⟨⟨field.ret.1,a,par,check.ret.getD 0⟩,
    ((findBlocks r).time + (findPrime (2^r) (A*(2^r)^B)).time) + field.time +
    (generators L k n m).time + formation (d/16) d v r (q^4) + check.time⟩

/-- Paper: `lem:outer-construction`.

[Final Version, Public construction and costs, p. 30](../../../paper/PCP-for-PPAD-final.pdf#page=30) -/
theorem public_spec {M : ℕ} (hm : 2^r ≤ M) (hu : q ≤ A*(2^r)^B)
    (ht : (generators L k n m).time ≤ walkBudget k n m M)
    (hs : let d := Fintype.card (BaseLabel t)
          let c := d/16
          8*c*d.choose c + 26*(4*c*Fintype.card (Torus s))*(2^r*r^9)*(r^9)^2 < q^4) :
    let run := publicRun e m A B L q hq f
    let x := run.ret.checks
    run.time ≤ constructionBudget k n m (Fintype.card (BaseLabel t)) (Fintype.card (Torus s)) A B M ∧
      (∀ b, FullMinors (scalarMatrix x b)) ∧
      allSlots L.perm (GaloisField q 4) f run.ret.labels ((mgg s).half.power t) run.ret.par x := by
  let _ := Fintype.ofFinite (GaloisField q 4)
  let d := Fintype.card (BaseLabel t)
  let v := Fintype.card (Torus s)
  let field := extensionRun q hq (2^r)
  let a := repeatLabels e m L
  let o := Listing.baseOrder t
  let par := reserved o
  let check := matrixRun L (Listing.torus s) o field.ret.2 ((mgg s).half.power t) par a f
  have hcard : Fintype.card (GaloisField q 4) = q^4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q 4 (by decide)]
  have hq' := hu.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hm B))
  have hQ := Nat.pow_le_pow_left hq' 4
  obtain ⟨time,x,hx,valid⟩ := checking_family L (Listing.torus s) o field.ret.2
    ((mgg s).half.power t) par a f (hcard.le.trans hQ) (by rw [hcard]; simpa only [mul_assoc] using hs)
  have hr := (Nat.lt_two_pow_self (n := r)).le.trans hm
  have hf : formation (d/16) d v r (q^4) ≤ formation (d/16) d v M ((A*M^B)^4) := by
    unfold formation Tables.charge Tables.width Tables.cells
    gcongr
  refine ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (prime_budget hm) (extension_budget q hq hm hq')) ht) hf) time,?_⟩
  have he : check.ret.getD 0 = x := by rw [show check.ret = some x from hx]; rfl
  change (∀ b, FullMinors (scalarMatrix (check.ret.getD 0) b)) ∧
    allSlots L.perm (GaloisField q 4) f a ((mgg s).half.power t) par (check.ret.getD 0)
  rw [he]
  exact valid

end
end PcpForPpad.Outer
