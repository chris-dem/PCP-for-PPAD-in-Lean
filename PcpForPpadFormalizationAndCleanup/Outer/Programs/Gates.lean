import PcpForPpadFormalizationAndCleanup.Outer.Programs.Routing

namespace PcpForPpad.Outer.Program
open Macro Finset
variable {K : Type} [Field K]

/-- Auxiliary. -/
def flag (K : Type) [Field K] (b : Bool) : K := if b then 1 else 0

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem boolean (x : K) : x * (x-1) = 0 ↔ ∃ b, x = flag K b := by
  simp [mul_eq_zero,sub_eq_zero,flag,Bool.exists_bool]

/-- Auxiliary. -/
def literal (b : Bool) (x : K) := if b then x else 1-x

/-- Auxiliary. -/
def gate (op : Bool → Bool → Bool) (x y : K) :=
  ∑ a : Bool, ∑ b : Bool, flag K (op a b) * literal a x * literal b y

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem gate_value (op : Bool → Bool → Bool) (x y : Bool) :
    gate op (flag K x) (flag K y) = flag K (op x y) := by
  have he (a b) : literal a (flag K b) = if a = b then (1:K) else 0 := by
    cases a <;> cases b <;> simp [literal,flag]
  simp [gate,he]

/-- Mask the comparison by the write bit and the presence of a comparison address.
Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
def residual (K : Type) [Field K] (r : Record) (b : Body) (w : Bool) :=
  flag K w * flag K r.cmp.isSome *
    (gate r.op (flag K (peek b (r.arg false))) (flag K (peek b (r.arg true))) -
      flag K (peek b r.cmp))

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem residual_zero (r : Record) (b : Body) (w : Bool) :
    residual K r b w = 0 ↔ r.accept b w := by
  have he (a b) : flag K a = flag K b ↔ a = b := by
    cases a <;> cases b <;> simp [flag]
  rw [residual,gate_value]
  change _ * (flag K (r.bit b) - _) = 0 ↔ _
  cases w <;> cases hc : r.cmp <;>
    simp [Record.accept,hc,show flag K false = 0 from rfl,show flag K true = 1 from rfl,
      sub_eq_zero,he]

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem frame_flag {n : ℕ} (I : EOLCircuitInstance n) (p : Phase)
    (k : ℕ) (b : Body) (w : Bool) :
    residual K (record I p k) b w = 0 ↔ Flag I p k w b :=
  (residual_zero _ _ _).trans (record_spec I p k w b).2

end PcpForPpad.Outer.Program
