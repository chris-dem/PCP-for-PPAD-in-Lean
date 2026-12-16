import PcpForPpadFormalizationAndCleanup.Outer.Programs.Buffer
import PcpForPpadFormalizationAndCleanup.Outer.Programs.Pivot

namespace PcpForPpad.Outer.Program
namespace Clock

/-- Buffer lengths in the order fixed at the start of one iteration.
At zero cutoff the old buffer already stands for the zero identity.
Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
structure State where
  old : ℕ
  new : ℕ
  focus : ℕ
  after : Bool
  deriving DecidableEq, Repr

variable (n m : ℕ)

/-- Auxiliary. -/
def period := 2*(n+m)+1

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
def tick (t : ℕ) : State :=
  ⟨min n (period n m - t), min n t, min m (min (t-n) (period n m-t-n)), decide (n+m < t)⟩

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem ends :
    tick n m 0 = ⟨n,0,0,false⟩ ∧ tick n m (period n m) = ⟨0,n,0,true⟩ := by
  simp [tick,period,State.mk.injEq]
  omega

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem safe (t : ℕ) :
    let s := tick n m t
    s.old ≤ n ∧ s.new ≤ n ∧ s.focus ≤ m ∧
    (if s.after then s.new = n else s.old = n) := by
  simp [tick,period]
  split <;> omega

/-- Each case has a unique reverse on canonical data. The middle transition
retains all buffers, and its inverse subtracts the same increment.
Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
inductive Move : State → State → Prop where
  | fill {i : ℕ} (h : i < n) :
      Move ⟨n,i,0,false⟩ ⟨n,i+1,0,false⟩
  | gather {i : ℕ} (h : i < m) :
      Move ⟨n,n,i,false⟩ ⟨n,n,i+1,false⟩
  | pivot : Move ⟨n,n,m,false⟩ ⟨n,n,m,true⟩
  | clear {i : ℕ} (h : i < m) :
      Move ⟨n,n,i+1,true⟩ ⟨n,n,i,true⟩
  | erase {i : ℕ} (h : i < n) :
      Move ⟨i+1,n,0,true⟩ ⟨i,n,0,true⟩

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem transitions (t : ℕ) (ht : t < period n m) :
    Move n m (tick n m t) (tick n m (t+1)) := by
  unfold period at ht
  by_cases a : t < n
  · convert @Move.fill n m _ a using 1 <;> simp [tick,period] <;> omega
  by_cases b : t < n+m
  · convert @Move.gather n m _ (show t-n < m by omega) using 1 <;>
      simp [tick,period] <;> omega
  by_cases c : t = n+m
  · convert @Move.pivot n m using 1 <;> simp [tick,period] <;> omega
  by_cases d : t ≤ n+2*m
  · convert @Move.clear n m _ (show n+2*m-t < m by omega) using 1 <;>
      simp [tick,period] <;> omega
  convert @Move.erase n m _ (show 2*(n+m)-t < n by omega) using 1 <;>
    simp [tick,period] <;> omega

/-- The selected buffer alternates by parity. The final length-n erasure
uses the direct comparison to the parent expression.
Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
def locate (M t : ℕ) :=
  if t < M * period n m then
    let j := t / period n m
    (j,decide (j%2 = 1),some (tick n m (t%period n m)),0)
  else (M,decide (M%2 = 1),none,n-(t-M*period n m))

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem locate_tick {M j t : ℕ} (h : j < M) (ht : t < period n m) :
    locate n m M (j * period n m + t) = (j,decide (j%2 = 1),some (tick n m t),0) := by
  have hp : 0 < period n m := by unfold period; omega
  have he : j * period n m + t < M * period n m := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ h)
    rw [Nat.succ_mul]
    omega
  have hd : (j * period n m + t) / period n m = j := by
    rw [Nat.mul_comm,Nat.mul_add_div hp,Nat.div_eq_of_lt ht,add_zero]
  simp [locate,he,hd,Nat.mod_eq_of_lt ht]

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem locate_cleanup (M t : ℕ) :
    locate n m M (M * period n m + t) = (M,decide (M%2 = 1),none,n-t) := by
  simp [locate]

end Clock
end PcpForPpad.Outer.Program
