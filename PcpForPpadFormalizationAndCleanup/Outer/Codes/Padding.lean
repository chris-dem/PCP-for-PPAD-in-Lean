import PcpForPpadFormalizationAndCleanup.Macrograph.Transcript
import PcpForPpadFormalizationAndCleanup.Complexity.Primitives
import PcpForPpadFormalizationAndCleanup.Cited

namespace PcpForPpad.Outer
open Cslib.Algorithms.Lean

/-- Auxiliary. -/
def tapeLog {n : ℕ} (I : EOLCircuitInstance n) :=
  bitBound (3 * (2*n + I.S.size + I.P.size)) + 1

/-- Auxiliary. -/
def padded (ℓ C : ℕ) := 2 * ((ℓ+C+1)/2)

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem tape_padding {n : ℕ} (I : EOLCircuitInstance n) {C : ℕ} (hc : 2 ≤ C) :
    let ℓ := tapeLog I
    let r := padded ℓ C
    Macro.height I = 2^ℓ ∧ Even r ∧ ℓ+C ≤ r ∧ r ≤ ℓ+C+2 ∧
    4 * Macro.height I ≤ 2^r ∧ 2^r ≤ 12 * 2^(C+2) * I.N := by
  let ℓ := tapeLog I
  have he : Macro.height I = 2^ℓ := by simp [ℓ,tapeLog,Macro.height,Macro.span,pow_succ']
  have hb := Macro.height_bound I
  rw [he] at hb
  refine ⟨he, even_two_mul _, by unfold padded; omega, by unfold padded; omega, ?_, ?_⟩
  · rw [he, show 4 = 2^2 by decide, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold padded ℓ
    omega
  · apply le_trans (b := 2^(ℓ+(C+2)))
    · apply Nat.pow_le_pow_right (by decide)
      unfold padded ℓ
      omega
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ hb).trans_eq (by ring)

/-- Auxiliary. -/
abbrev Triple := ℕ × ℕ × ℕ

/-- Auxiliary. -/
def blockTest (r : ℕ) (x : Triple) : TimeM ℕ Bool :=
  ⟨decide (x.1.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime ∧ x.1+x.2.1+x.2.2+3 = r),
    256 * (r+1) * (bitBound r)^2⟩

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
def findBlocks (r : ℕ) :=
  let xs := List.range r
  Charged.search (blockTest r) (xs ×ˢ (xs ×ˢ xs))

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem blocks (hg : TernaryGoldbachEventually) :
    ∃ C₀, ∀ ℓ C : ℕ, C₀ ≤ C →
      let r := padded ℓ C
      (findBlocks r).time ≤ r^3 * (256 * (r+1) * (bitBound r)^2 + 1) ∧
      ∃ p q t, (findBlocks r).ret = some (p,q,t) ∧
        p.Prime ∧ q.Prime ∧ t.Prime ∧ p+q+t+3 = r := by
  obtain ⟨n,h⟩ := hg
  refine ⟨n+5, fun ℓ C hc => ?_⟩
  let r := padded ℓ C
  have ho : Odd (r-3) := ⟨(ℓ+C+1)/2 - 2, by unfold r padded; omega⟩
  obtain ⟨a,b,c,ha,hb,hc',he⟩ := h (r-3) (by unfold r padded; omega) ho
  have hr : 3 ≤ r := by unfold r padded; omega
  let xs := List.range r
  obtain ⟨ht,hn,hs⟩ := Charged.search_spec (test := blockTest r)
    (xs ×ˢ (xs ×ˢ xs)) (B := 256 * (r+1) * (bitBound r)^2) (fun _ _ => le_rfl)
  refine ⟨by simpa [List.length_product,xs,findBlocks,r,pow_succ,mul_assoc] using ht, ?_⟩
  cases e : (findBlocks r).ret with
  | none =>
    exact False.elim (hn.mp e (a,b,c) (by simp [xs]; omega)
      (by simp [blockTest,ha,hb,hc']; omega))
  | some x =>
    refine ⟨x.1,x.2.1,x.2.2,rfl,?_⟩
    simpa [blockTest,r] using (hs x e).2

end PcpForPpad.Outer
