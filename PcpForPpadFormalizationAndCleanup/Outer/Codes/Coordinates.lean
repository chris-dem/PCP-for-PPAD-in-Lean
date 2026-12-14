import PcpForPpadFormalizationAndCleanup.Outer.Codes.Group
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Padding

namespace PcpForPpad.Outer
open Multiplicative
noncomputable section

/-- Auxiliary. -/
abbrev Bits (I : Type) := I → ZMod 2

variable {I H : Type} [Group H] (ρ : H →* Equiv.Perm I)

/-- Auxiliary. -/
def shift (u : H) : Bits I ≃+ Bits I where
  toFun x i := x (ρ u⁻¹ i)
  invFun x i := x (ρ u i)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' _ _ := rfl

@[simp] lemma shift_one (x : Bits I) : shift ρ 1 x = x := by ext; simp [shift]

lemma shift_mul (u v : H) (x : Bits I) :
    shift ρ (u*v) x = shift ρ u (shift ρ v x) := by ext; simp [shift]

/-- Auxiliary. -/
def onBits : H →* MulAut (Multiplicative (Bits I)) where
  toFun u := AddEquiv.toMultiplicative (shift ρ u)
  map_one' := by
    apply MulEquiv.ext
    intro x
    exact congrArg ofAdd (shift_one ρ x.toAdd)
  map_mul' u v := by
    apply MulEquiv.ext
    intro x
    exact congrArg ofAdd (shift_mul ρ u v x.toAdd)

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
abbrev Gamma := SemidirectProduct (Multiplicative (Bits I)) H (onBits ρ)

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
def coords : Gamma ρ ≃ Bits I × H where
  toFun k := (shift ρ k.right⁻¹ k.left.toAdd, k.right)
  invFun p := ⟨ofAdd (shift ρ p.2 p.1), p.2⟩
  left_inv k := by simp [← shift_mul]
  right_inv p := by simp [← shift_mul]

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem left_move (a k : Gamma ρ) :
    coords ρ (a*k) =
      ((coords ρ k).1 + shift ρ k.right⁻¹ (coords ρ a).1, a.right*k.right) := by
  change (shift ρ (a.right*k.right)⁻¹ (a.left.toAdd + shift ρ a.right k.left.toAdd), _) = _
  simp [coords, map_add, ← shift_mul, add_comm, mul_assoc]

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem right_move (k a : Gamma ρ) :
    coords ρ (k*a) =
      (shift ρ a.right⁻¹ ((coords ρ k).1 + a.left.toAdd), k.right*a.right) := by
  change (shift ρ (k.right*a.right)⁻¹ (k.left.toAdd + shift ρ k.right a.left.toAdd), _) = _
  simp [coords, map_add, ← shift_mul, mul_assoc]

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem inverse_move (k : Gamma ρ) :
    k⁻¹ = (⟨ofAdd (- (coords ρ k).1), k.right⁻¹⟩ : Gamma ρ) := by
  change (⟨ofAdd (shift ρ k.right⁻¹ (- k.left.toAdd)), k.right⁻¹⟩ : Gamma ρ) = _
  rw [map_neg]; rfl

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem square (a b k : Gamma ρ) : a*(k*b) = a*k*b := (mul_assoc ..).symm

/-- Auxiliary. -/
def orbit (ν : Bits I) := Set.range fun u => shift ρ u ν

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem orbit_bound [Finite H] (ν : Bits I) : Nat.card (orbit ρ ν) ≤ Nat.card H :=
  Nat.card_le_card_of_surjective (Set.rangeFactorization (fun u => shift ρ u ν))
    Set.rangeFactorization_surjective

variable [Fintype I]

/-- Auxiliary. -/
def dotBit (x y : Bits I) := ∑ i, x i * y i

/-- Auxiliary. -/
def walsh (J : Type) [CommRing J] (ν x : Bits I) : J := (-1)^((dotBit ν x).val)

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem walsh_add (J : Type) [CommRing J] (ν x y : Bits I) :
    walsh J ν (x+y) = walsh J ν x * walsh J ν y := by
  have ha : dotBit ν (x+y) = dotBit ν x + dotBit ν y := by
    simp [dotBit, mul_add, Finset.sum_add_distrib]
  unfold walsh
  rw [ha, ZMod.val_add, ← pow_add, ← neg_one_pow_eq_pow_mod_two]

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem walsh_shift (J : Type) [CommRing J] (ν x : Bits I) (u : H) :
    walsh J ν (shift ρ u x) = walsh J (shift ρ u⁻¹ ν) x := by
  have he : dotBit ν (shift ρ u x) = dotBit (shift ρ u⁻¹ ν) x := by
    apply Fintype.sum_equiv (ρ u⁻¹)
    intro i
    simp [shift]
  rw [walsh, walsh, he]

variable {r : ℕ} (G : IndexGroup r)

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem IndexGroup.order :
    Nat.card (Gamma G.perm) = 2^r * Nat.card G.H ∧
    Nat.card (Gamma G.perm) ≤ 2^r * r^9 := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Bits,
    Nat.card_fun, Nat.card_zmod, G.sizes.1]
  exact ⟨rfl,Nat.mul_le_mul_left _ G.sizes.2⟩

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem layout (hg : TernaryGoldbachEventually) (cutoff : ℕ) :
    ∃ C : ℕ, cutoff ≤ C ∧ ∀ {n : ℕ} (I : EOLCircuitInstance n),
      let r := padded (tapeLog I) C
      ∃ G : IndexGroup r, (findBlocks r).ret = some (G.a,G.b,G.c) ∧
        4 * Macro.height I ≤ 2^r ∧ Nat.card (Gamma G.perm) ≤ 12 * 2^(C+2) * I.N * r^9 := by
  obtain ⟨C₀,h⟩ := blocks hg
  let C := C₀+cutoff+2
  refine ⟨C, by unfold C; omega, fun {n} I => ?_⟩
  obtain ⟨p,q,t,he,hp,hq,ht,hs⟩ := (h (tapeLog I) C (by unfold C; omega)).2
  let G : IndexGroup (padded (tapeLog I) C) := ⟨p,q,t,⟨hp⟩,⟨hq⟩,⟨ht⟩,hs⟩
  obtain ⟨_,_,_,_,hl,hu⟩ := tape_padding I (C := C) (by unfold C; omega)
  exact ⟨G,he,hl,G.order.2.trans (Nat.mul_le_mul_right _ hu)⟩

end
end PcpForPpad.Outer
