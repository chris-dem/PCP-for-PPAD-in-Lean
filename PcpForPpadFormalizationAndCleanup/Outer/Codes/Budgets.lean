import PcpForPpadFormalizationAndCleanup.Outer.Codes.WireTest
import PcpForPpadFormalizationAndCleanup.Complexity.Bounds

namespace PcpForPpad.Outer
open Walk Finset Cslib.Algorithms.Lean
noncomputable section

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem logarithmic {n r B : ℕ} (hn : 2 ≤ n) (h : 2^r ≤ B*n) :
    r ≤ (B+3)*bitBound n := by
  have hb : bitBound (2^r) ≤ (B+3+0) * bitBound n :=
    address_log_bound hn (by simpa using h)
  apply le_trans _ hb
  calc
    r = Nat.clog 2 (2^r) := (Nat.clog_pow 2 r (by decide)).symm
    _ ≤ _ := Nat.clog_mono_right _ (by omega)

/-- Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem field_bits {A B r p : ℕ} (h : p ≤ A*(2^r)^B) :
    p^4 ≤ 2^((A+r*B)*4) := by
  have ha := Nat.lt_two_pow_self (n := A)
  rw [pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (h.trans (Nat.mul_le_mul_right _ ha.le)) _

/-- Auxiliary. -/
def localCharge (d B r u c : ℕ) :=
  4 * decodeCharge d B r u + 16 * (d+1)*(u+c+1)^2*(B+1)

/-- The local budget counts the four lists of solves, joint verification,
transported reads, majority and output. B bounds an entry operation.
Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
def runCorrection {G D K U C : Type} [Field K] [DecidableEq K] [Fintype G]
    [Fintype D] [Fintype U] [Fintype C] {n : ℕ} (P : Walk G D)
    (tw : D → Equiv.Perm (U → K)) (L : Bool → LocalCode D K)
    (e : Fin n ≃ D) (B k : ℕ) (x : G → Symbol D U C K) :=
  let r := max (L false).checks.length (L true).checks.length
  let cost := localCharge n B r (Fintype.card U) (Fintype.card C)
  let pass := fun z => (⟨step P (correct tw L e B k) z,Fintype.card G * cost⟩ :
    TimeM ℕ (G → Symbol D U C K))
  Charged.loop pass (rounds G) x

/-- Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem run_spec {G D K U C : Type} [Field K] [DecidableEq K] [Fintype G] [Nonempty G]
    [Fintype D] [Nonempty D] [Fintype U] [Fintype C] {n : ℕ} {l δ : ℝ} (P : Walk G D)
    (tw : D → Equiv.Perm (U → K)) (L : Bool → LocalCode D K)
    (e : Fin n ≃ D) (B : ℕ) (hδ : 0 < δ) (hu : δ ≤ 1) (hd : ∀ b, Separated (L b).valid δ)
    (hp : P.Contracts l) (hl : 0 ≤ l) (hb : l ≤ δ/16)
    {y : Packed G D (U → K)} (hy : (checkedAxis P tw L).Exact y) (c : C → Bool)
    (S : Set G) (hs : density S < δ/4) (x : G → Symbol D U C K)
    (hx : agrees S x (canonical y c)) :
    let r := max (L false).checks.length (L true).checks.length
    let run := runCorrection P tw L e B ⌈δ/2 * Fintype.card D⌉₊ x
    run.ret = canonical y c ∧ run.time ≤
      (Fintype.card G+2) * (Fintype.card G * localCharge n B r (Fintype.card U) (Fintype.card C)) := by
  intro r run
  have h := correction_cost (correct tw L e B ⌈δ/2 * Fintype.card D⌉₊) P
    (localCharge n B r (Fintype.card U) (Fintype.card C)) (rounds G) x
  have hr : rounds G ≤ Fintype.card G + 2 := by
    unfold rounds
    apply Nat.add_le_add_right
    exact (Nat.clog_mono_right 2 (Nat.le_add_right _ 2)).trans (bitBound_linear _)
  exact ⟨h.1.trans (recover P tw L e B hδ hu hd hp hl hb hy c S hs x hx),
    h.2.trans (Nat.mul_le_mul_right _ hr)⟩

end
end PcpForPpad.Outer
