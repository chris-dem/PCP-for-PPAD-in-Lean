import PcpForPpadFormalizationAndCleanup.Cost
import PcpForPpadFormalizationAndCleanup.Foundations.EncodingBounds

namespace PcpForPpad

/-- Paper: `lem:bounds`.

[Final Version, Composition of sizes, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
theorem PolySize.comp {α β γ : Type*} {f : α → β} {g : β → γ}
    {a : α → ℕ} {b : β → ℕ} {c : γ → ℕ} (hg : PolySize g b c) (hf : PolySize f a b) :
    PolySize (g ∘ f) a c := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨q.comp p, fun i => ?_⟩
  rw [Polynomial.eval_comp]
  exact (hq _).trans (Polynomial.eval_mono q (hp i))

/-- Paper: `lem:bounds`.

[Final Version, Composition of sizes, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
theorem polylog_comp {n m v C D a b : ℕ} (hn : 2 ≤ n)
    (hm : m ≤ C * n * bitBound n ^ a) (hv : v ≤ D * m * bitBound m ^ b) :
    v ≤ D * C * (C + 3 + a) ^ b * n * bitBound n ^ (a + b) := by
  have h := address_log_bound hn hm
  refine hv.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left D hm) (Nat.pow_le_pow_left h b)).trans ?_)
  rw [pow_add, mul_pow]
  exact le_of_eq (by ring)

/-- Paper: `lem:bounds`.

[Final Version, Composition of sizes, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
theorem bitBound_linear (n : ℕ) : bitBound n ≤ n + 1 :=
  Nat.clog_le_of_le_pow (n + 1).lt_two_pow_self

end PcpForPpad
