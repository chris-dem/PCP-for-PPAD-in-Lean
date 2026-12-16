import PcpForPpadFormalizationAndCleanup.Outer.Programs.Modes

namespace PcpForPpad.Outer.Program
variable {r q : ℕ} (L : IndexGroup r) (K : Type) [Field K] [CharP K q]

/-- Every prime divisor of a projective factor comes from p, p-1 or p+1.
No comparison of the whole group order with the characteristic is needed.
Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem denominators (hq : 2^r < q) :
    (2:K) ≠ 0 ∧ (Fintype.card L.H : K) ≠ 0 := by
  have hr := Nat.lt_two_pow_self (n := r)
  have he := L.size
  have small (i : ℕ) (hi : 0 < i) (hs : i ≤ r) : (i:K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K q]
    exact fun hd => (show i < q by omega).not_ge (Nat.le_of_dvd hi hd)
  have factor (p : ℕ) [hp : Fact p.Prime] (hs : p+1 ≤ r) :
      (Nat.card (Factor p) : K) ≠ 0 := by
    have := hp.out.two_le
    have hd : p^2 - 1 = (p-1)*(p+1) := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ p)
      rw [Nat.add_sub_cancel_left]
      exact Nat.sub_eq_of_eq_add (by ring)
    rw [factor_count,hd,Nat.cast_mul,Nat.cast_mul]
    exact mul_ne_zero (small _ (by omega) (by omega))
      (mul_ne_zero (small _ (by omega) (by omega)) (small _ (by omega) hs))
  refine ⟨by simpa using small 2 (by decide) (by omega),?_⟩
  rw [← Nat.card_eq_fintype_card,IndexGroup.H,Nat.card_prod,Nat.card_prod,
    Nat.cast_mul,Nat.cast_mul]
  exact mul_ne_zero (factor L.a (by omega))
    (mul_ne_zero (factor L.b (by omega)) (factor L.c (by omega)))

end PcpForPpad.Outer.Program
