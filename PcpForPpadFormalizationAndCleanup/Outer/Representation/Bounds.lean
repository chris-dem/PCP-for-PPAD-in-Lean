import PcpForPpadFormalizationAndCleanup.Macrograph.Labels
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Polynomial

namespace PcpForPpad.Outer.Evolution

/-- Auxiliary. -/
def width (N base L : ℕ) := (bitBound N + base)^L

/-- Separate the base from the exponent. Enlarging the base only changes padding.
Paper: `lem:outer-size`.

[Final Version, Width and costs, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem padding {N A B r m E L base : ℕ} (hr : r ≤ B*bitBound N)
    (hm : m ≤ A*r^E) (hb : A*B^E ≤ base) (hl : E < L) :
    ∃ pad : ℕ, m+pad = width N base L := by
  refine ⟨width N base L - m,Nat.add_sub_of_le ?_⟩
  unfold width
  calc
    m ≤ A * (B*bitBound N)^E := hm.trans (by gcongr)
    _ = A*B^E * bitBound N^E := by rw [mul_pow,mul_assoc]
    _ ≤ (bitBound N + base) * (bitBound N + base)^E := by gcongr <;> omega
    _ ≤ _ := by
      rw [← pow_succ']
      apply Nat.pow_le_pow_right _ hl
      have hh : 0 < bitBound N := Nat.clog_pos (by decide) (by omega)
      omega

/-- Paper: `lem:outer-size`.

[Final Version, Width and costs, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem total_size {N C r : ℕ} (L : IndexGroup r) (base d : ℕ) (hN : 2 ≤ N)
    (hr : 2^r ≤ C*N) :
    Nat.card (Gamma L.perm) * width N base d ≤
      C * (C+3)^9 * (1+base)^d * N * bitBound N^(9+d) := by
  have hh : 1 ≤ bitBound N := Nat.clog_pos (by decide) (by omega)
  have he : bitBound N + base ≤ (1+base)*bitBound N := by nlinarith
  unfold width
  refine (Nat.mul_le_mul (L.order.2.trans (Nat.mul_le_mul hr
    (Nat.pow_le_pow_left (logarithmic hN hr) 9))) (Nat.pow_le_pow_left he d)).trans_eq ?_
  rw [pow_add,mul_pow,mul_pow]
  ring

/-- All macro bits fit in distinct sites, leaving the clock in repeated control.
Paper: `lem:outer-size`.

[Final Version, Width and costs, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem capacity {n r : ℕ} (I : EOLCircuitInstance n) (L : IndexGroup r)
    (hr : 8 * Macro.height I ≤ 2^r) :
    Macro.bits I ≤ Nat.card (Gamma L.perm) := by
  have hh := (Macro.label_size I).1
  have hw : Nat.clog 2 (4*Macro.height I) ≤ 4*Macro.height I :=
    Nat.clog_le_of_le_pow (4*Macro.height I).lt_two_pow_self.le
  rw [L.order.1]
  exact le_trans (by omega : Macro.bits I ≤ 2^r) (Nat.le_mul_of_pos_right _ Nat.card_pos)

/-- Auxiliary. -/
def exponent : ℕ → ℕ
  | 0 => 20
  | a+1 => 6*exponent a + 20

/-- Auxiliary. -/
def constant (C : ℕ) : ℕ → ℕ
  | 0 => C
  | a+1 => C * (constant C a + 1)^6

/-- Paper: `lem:outer-size`.

[Final Version, Width and costs, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem descriptions (T : ℕ → ℕ) (C r : ℕ) (hr : 1 ≤ r)
    (h₀ : T 0 ≤ C*r^20) (hs : ∀ i, T (i+1) ≤ C*r^20*(T i + 1)^6) (i : ℕ) :
    T i ≤ constant C i * r^exponent i := by
  induction i with
  | zero => exact h₀
  | succ i ih =>
    have hb : T i + 1 ≤ (constant C i + 1)*r^exponent i := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add ih (Nat.one_le_pow _ _ hr)
    refine (hs i).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 6)).trans_eq ?_)
    rw [constant,exponent,pow_add,Nat.mul_comm 6,pow_mul,mul_pow]
    ring

/-- Correction trees charge one copy of the one-round circuit at each internal node.
Paper: `lem:outer-size`.

[Final Version, Width and costs, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
def work (q gates : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => gates + q*work q gates t

/-- Paper: `lem:outer-size`.

[Final Version, Width and costs, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem fixed_exponent {L C d localGates finalGates : ℕ} (q ports t : ℕ)
    (ha : localGates ≤ C*L^d) (hb : finalGates ≤ C*L^d) :
    finalGates + ports * work q localGates t ≤
      (C + ports*work q C t)*L^d := by
  have he : work q localGates t ≤ work q C t * L^d := by
    induction t with
    | zero => simp [work]
    | succ t ih =>
      rw [work,work,add_mul,mul_assoc]
      exact Nat.add_le_add ha (Nat.mul_le_mul_left _ ih)
  rw [add_mul,mul_assoc]
  exact Nat.add_le_add hb (Nat.mul_le_mul_left _ he)

end PcpForPpad.Outer.Evolution
