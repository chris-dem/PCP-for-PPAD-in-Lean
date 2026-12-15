import PcpForPpadFormalizationAndCleanup.Outer.Codes.Quartic
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Field
import PcpForPpadFormalizationAndCleanup.Complexity.Bounds

namespace PcpForPpad.Outer
open Cslib.Algorithms.Lean
noncomputable section

/-- Auxiliary. -/
def primeBudget (M U : ℕ) :=
  M^3 * (256*(M+1)*(M+1)^2+1) + (U+1)*(128*(U+1)*(U+1)^2+1)

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem prime_budget {r M A B : ℕ} (hm : 2^r ≤ M) :
    (findBlocks r).time + (findPrime (2^r) (A*(2^r)^B)).time ≤ primeBudget M (A*M^B) := by
  let xs := List.range r
  have ht := (Charged.search_spec (test := blockTest r) (xs ×ˢ (xs ×ˢ xs))
    (B := 256*(r+1)*(bitBound r)^2) (fun _ _ => le_rfl)).1
  have ht' : (findBlocks r).time ≤ r^3 * (256*(r+1)*(bitBound r)^2+1) := by
    simpa [List.length_product,xs,findBlocks,pow_succ,mul_assoc] using ht
  let q := A*(2^r)^B
  have hs := (Charged.search_spec (test := primeTest (2^r) q) (List.range (q+1))
    (B := 128*(q+1)*(bitBound q)^2) (fun _ _ => le_rfl)).1
  rw [List.length_range] at hs
  have hr := (Nat.lt_two_pow_self (n := r)).le.trans hm
  have hq : q ≤ A*M^B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
  have hr' := (bitBound_linear r).trans (Nat.add_le_add_right hr 1)
  have hq' := (bitBound_linear q).trans (Nat.add_le_add_right hq 1)
  refine (Nat.add_le_add ht' hs).trans ?_
  unfold primeBudget
  gcongr

/-- Auxiliary. -/
def extensionBudget (M U : ℕ) :=
  U*(M+1)^2*(1024*(U+1)^2+1) +
  U*(U*(1024*(U+1)^2+1)+1) + U^2*(U^2*(65536*(U+1)^2+1)+1)

variable (q : ℕ) [Fact q.Prime] (hq : 2 < q)

/-- Scan all possible roots with the naive power tests, and find the
two quadratic parameters in the residue and ordered-pair listings.
Paper: `lem:outer-field`.

[Final Version, The evaluation field, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
def extensionRun (m : ℕ) : TimeM ℕ (Option ℕ × Listing (GaloisField q 4)) :=
  let F := FieldData.prime q hq
  let B := 1024*(bitBound q)^2
  ⟨(findRoot q m,FieldData.quarticListing q hq),
    q*(m+1)^2*(B+1) + (F.search B).time +
      ((F.extend B).search (65536*(bitBound q)^2)).time⟩

/-- Paper: `lem:outer-field`.

[Final Version, The evaluation field, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem extension_budget {m M U : ℕ} (hm : m ≤ M) (hu : q ≤ U) :
    (extensionRun q hq m).time ≤ extensionBudget M U := by
  let F := FieldData.prime q hq
  let B := 1024*(bitBound q)^2
  have h₁ := (F.search_spec B).1
  have h₂ := ((F.extend B).search_spec (65536*(bitBound q)^2)).1
  rw [show (F.extend B).listing.size = q^2 by rw [pow_two]; rfl] at h₂
  rw [show F.listing.size = q by rfl] at h₁
  refine Nat.add_le_add (Nat.add_le_add ?_ (h₁.trans ?_)) (h₂.trans ?_)
  all_goals
    have := (bitBound_linear q).trans (Nat.add_le_add_right hu 1)
    try dsimp only [B]
    gcongr

end
end PcpForPpad.Outer
