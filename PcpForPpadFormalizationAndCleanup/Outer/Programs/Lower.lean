import PcpForPpadFormalizationAndCleanup.Outer.Programs.Compile
import PcpForPpadFormalizationAndCleanup.Outer.Programs.Hadamard

namespace PcpForPpad.Outer.Program
open Walk Finset
noncomputable section

variable {r n : ℕ} (L : IndexGroup r) [DecidableEq L.Bit] {K : Type} [Field K]

/-- Auxiliary. -/
def locate (i : L.Bit) : Fin 3 × Fin r :=
  let test := fun u : Fin 3 × Fin r =>
    decide (L.perm ((rotations L u.1)^u.2.val) (starts L u.1) = i)
  ((List.finRange 3 ×ˢ List.finRange r).find? test).getD (0,⟨0,by have := L.size; omega⟩)

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem locate_spec (i : L.Bit) :
    shift L.perm ((rotations L (locate L i).1)^(locate L i).2.val)
      (firstBits L (locate L i).1) = Pi.single i 1 := by
  unfold firstBits
  rw [shift_bit]
  suffices L.perm ((rotations L (locate L i).1)^(locate L i).2.val)
      (starts L (locate L i).1) = i by rw [this]
  let test := fun u : Fin 3 × Fin r =>
    decide (L.perm ((rotations L u.1)^u.2.val) (starts L u.1) = i)
  unfold locate
  dsimp only
  cases h : (List.finRange 3 ×ˢ List.finRange r).find? test with
  | none =>
    obtain ⟨b,t,ht,he⟩ := aligned L i
    exact False.elim (List.find?_eq_none.mp h (b,⟨t,ht⟩) (by simp) (decide_eq_true he))
  | some u =>
    have hu := of_decide_eq_true (show decide (L.perm ((rotations L u.1)^u.2.val)
      (starts L u.1) = i) = true from List.find?_some (p := test) h)
    simp only [Option.getD_some]
    exact hu

variable (e : Fin n ↪ L.Bit)

/-- Auxiliary. -/
def address (k : Gamma L.perm) : Address n := fun i => (coords L.perm k).1 (e i)

omit [Field K] in
lemma address_toggle (k : Gamma L.perm) (i : Fin n) :
    address L e (k * translateBy L.perm (Pi.single (e i) 1)) = toggle i (address L e k) := by
  funext j
  unfold address
  rw [right_move]
  simp only [translateBy,inv_one,shift_one]
  change ((coords L.perm k).1 + (Pi.single (e i) 1 : Bits L.Bit)) (e j) = _
  by_cases h : j = i
  · subst j; simp [toggle]; rfl
  · simp [toggle,h]

/-- Auxiliary. -/
def lower : Op n K → Code K
  | .keep => .keep
  | .scale a => .scale a
  | .flip i => let u := locate L (e i); .align u.1 u.2.val (.pull u.1 0)
  | .weight i a =>
    let u := locate L (e i)
    .add (.scale ((a 0+a 1)/2))
      (.seq (.align u.1 u.2.val (.sign u.1)) (.scale ((a 0-a 1)/2)))
  | .add p q => .add (lower p) (lower q)
  | .seq p q => .seq (lower p) (lower q)

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem lower_size (p : Op n K) : (lower L e p).size ≤ (2*r+6)*p.size := by
  induction p with
  | keep | scale => simp [lower,Code.size,Op.size]
  | flip i | weight i =>
    have := (locate L (e i)).2.isLt
    simp only [lower,Code.align,Code.size,Code.repeat_size,Op.size,mul_one]
    omega
  | add p q hp hq | seq p q hp hq =>
    simp only [lower,Op.size,Code.size,mul_add,mul_one]
    omega

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem lower_run (h2 : (2:K) ≠ 0) (p : Op n K) (f : ArrayK n K) :
    Code.eval L (lower L e p) (f ∘ address L e) = p.run f ∘ address L e := by
  induction p generalizing f with
  | keep | scale => rfl
  | flip i =>
    funext k
    simp only [lower,Code.align_flip,locate_spec,Function.comp_apply,address_toggle,Op.run]
  | weight i a =>
    funext k
    simp only [lower,Code.eval,Code.align_sign,locate_spec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Function.comp_apply,Op.run]
    rw [← mul_assoc,← add_mul,bit_multiplier K _ h2]
    have he : dotBit (Pi.single (e i) 1) (coords L.perm k).1 = asZ (address L e k i) := by
      simp [dotBit,Pi.single_apply]
      rfl
    rw [he]
    generalize address L e k i = b
    fin_cases b <;> rfl
  | add p q hp hq => simp only [lower,Code.eval,hp,hq]; rfl
  | seq p q hp hq => simp only [lower,Code.eval,hp,hq]; rfl

end
end PcpForPpad.Outer.Program
