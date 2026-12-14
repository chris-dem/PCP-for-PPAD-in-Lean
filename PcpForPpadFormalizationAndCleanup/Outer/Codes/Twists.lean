import PcpForPpadFormalizationAndCleanup.Outer.Codes.Coordinates

namespace PcpForPpad.Outer
noncomputable section

/-- None is the scalar type. A matrix type chooses the distinguished block
and independently enables left and right multiplication.
Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
abbrev Slot := Option (Fin 3 × Bool × Bool)

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem slot_count : Fintype.card Slot = 13 ∧ Fintype.card (Bool × Slot) = 26 := by
  simp [Slot]

variable {I H : Type} [Group H] [Fintype I] [Fintype H] [DecidableEq H]
  (ρ : H →* Equiv.Perm I) (J : Type) [Field J] (e : Bits I)

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
def signed (k : Gamma ρ) : Matrix H H J := Matrix.of fun i j =>
  if i = k.right * j then walsh J (shift ρ i e) k.left.toAdd else 0

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem signed_mul (a b : Gamma ρ) :
    signed ρ J e (a*b) = signed ρ J e a * signed ρ J e b := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (b.right*j)]
  · change (if i = a.right * b.right * j then
      walsh J (shift ρ i e) (a.left.toAdd + shift ρ a.right b.left.toAdd) else 0) = _
    simp only [signed,Matrix.of_apply,ite_true,mul_assoc,walsh_add,walsh_shift,← shift_mul]
    by_cases h : i = a.right * (b.right * j)
    · simp [h]
    · simp [h]
  · intro l _ hl
    simp [signed,hl]
  · simp

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
def representation : Gamma ρ →* Matrix H H J where
  toFun := signed ρ J e
  map_mul' := signed_mul ρ J e
  map_one' := by
    ext i j
    simp [signed,walsh,dotBit,Matrix.one_apply]

/-- Auxiliary. -/
def enabled (b : Bool) (k : Gamma ρ) := if b then k else 1

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
def leftTwist (b : Bool) (k : Gamma ρ) : Matrix H H J ≃ₗ[J] Matrix H H J where
  toFun X := representation ρ J e (enabled ρ b k) * X
  invFun X := representation ρ J e (enabled ρ b k)⁻¹ * X
  left_inv X := by dsimp only; rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  right_inv X := by dsimp only; rw [← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
def rightTwist (b : Bool) (k : Gamma ρ) : Matrix H H J ≃ₗ[J] Matrix H H J where
  toFun X := X * representation ρ J e (enabled ρ b k)
  invFun X := X * representation ρ J e (enabled ρ b k)⁻¹
  left_inv X := by dsimp only; rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  right_inv X := by dsimp only; rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := by simp

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem twist_commute (a b : Bool) (g h : Gamma ρ) (X : Matrix H H J) :
    leftTwist ρ J e a g (rightTwist ρ J e b h X) =
    rightTwist ρ J e b h (leftTwist ρ J e a g X) := (mul_assoc ..).symm

variable {T : Type} {E : T → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module J (E i)]

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
def blockTwist (L : ∀ i, E i ≃ₗ[J] E i) : (∀ i, E i) ≃ₗ[J] (∀ i, E i) where
  toFun x i := L i (x i)
  invFun x i := (L i).symm (x i)
  left_inv _ := funext fun _ => LinearEquiv.symm_apply_apply _ _
  right_inv _ := funext fun _ => LinearEquiv.apply_symm_apply _ _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem block_commute (A B : ∀ i, E i ≃ₗ[J] E i) (h : ∀ i, Function.Commute (A i) (B i)) :
    Function.Commute (blockTwist J A) (blockTwist J B) := fun x => funext fun i => h i (x i)

end
end PcpForPpad.Outer
