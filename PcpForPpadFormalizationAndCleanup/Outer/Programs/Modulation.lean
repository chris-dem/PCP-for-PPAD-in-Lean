import PcpForPpadFormalizationAndCleanup.Outer.Programs.Lines

namespace PcpForPpad.Outer.Program
open Walk Finset
noncomputable section

variable {I H V D : Type} [Group H] [Fintype I] [Fintype H] [DecidableEq H]
  (ρ : H →* Equiv.Perm I) (K : Type) [Field K] (e : Bits I)

/-- Auxiliary. -/
def inflate (k : Gamma ρ) : (Unit → K) →ₗ[K] (H × H → K) where
  toFun x i := x () * signed ρ K e k i.1 i.2
  map_add' x y := by funext i; simp [add_mul]
  map_smul' t x := by funext i; simp [mul_assoc]

/-- Auxiliary. -/
def collapse (K : Type) [Field K] (H : Type) [Group H] [Fintype H] :
    (H × H → K) →ₗ[K] (Unit → K) where
  toFun x _ := ∑ i, x (i,1)
  map_add' _ _ := by funext i; simp [sum_add_distrib]
  map_smul' _ _ := by funext i; simp [mul_sum]

/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem extract_sign (k : Gamma ρ) (x : Unit → K) :
    collapse K H (inflate ρ K e k x) = walsh K e (coords ρ k).1 • x := by
  funext u
  change ∑ i, x () * signed ρ K e k i 1 = _
  rw [← mul_sum]
  simp [signed,coords,walsh_shift ρ,mul_comm]

variable (freq : Fin 3 → Bits I) (g : V × D → Gamma ρ) (b : Fin 3)

/-- Auxiliary. -/
def matrixTwist (l r a : Bool) (i : V × D) : (H × H → K) ≃ₗ[K] (H × H → K) :=
  slotMap ρ K freq g a i (some (b,l,r))

/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem covariant (i : V × D) (k : Gamma ρ) (z : Unit → K) :
    inflate ρ K (freq b) (g i*k) z =
      matrixTwist ρ K freq g b true false true i (inflate ρ K (freq b) k z) := by
  apply (matrixView K H).injective
  change z () • signed ρ K (freq b) (g i*k) =
    (matrixView K H) ((matrixView K H).symm
      (signed ρ K (freq b) (g i) * (z () • signed ρ K (freq b) k)))
  rw [LinearEquiv.apply_symm_apply,signed_mul,Matrix.mul_smul]

/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem untwisted (a : Bool) (i : V × D) :
    matrixTwist ρ K freq g b false false a i = LinearEquiv.refl _ _ := by
  apply LinearEquiv.ext
  intro z
  cases a
  · change (matrixView K H).symm (matrixView K H z * representation ρ K (freq b) 1) = z
    rw [map_one,mul_one,LinearEquiv.symm_apply_apply]
  · change (matrixView K H).symm (representation ρ K (freq b) 1 * matrixView K H z) = z
    rw [map_one,one_mul,LinearEquiv.symm_apply_apply]

variable [Fintype V] [Fintype D]
  (L : Bool → LocalCode (V × D) K) (J : Set (V × D))

/-- The first comparison uses the twisted left system. The intermediate
and the untwisted matrix target have the same right system.
Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem lift_scalar {x : Line (Gamma ρ) (V × D) Unit K} {f : Gamma ρ → Unit → K}
    (hx : Certifies (leftCayley g) (fun _ => LinearEquiv.refl _ _) L J x f) :
    Certifies (leftCayley g) (matrixTwist ρ K freq g b true false true) L J
      (fun s i k => inflate ρ K (freq b) k (x s i k)) (fun k => inflate ρ K (freq b) k (f k)) ∧
    matrixTwist ρ K freq g b true false false = matrixTwist ρ K freq g b false false false :=
  ⟨hx.map _ _ (covariant ρ K freq g b),rfl⟩

/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem contract_scalar {x : Line (Gamma ρ) (V × D) (H × H) K}
    (f : Gamma ρ → Unit → K)
    (hx : Certifies (leftCayley g) (matrixTwist ρ K freq g b false false true) L J x
      (fun k => inflate ρ K (freq b) k (f k))) :
    Certifies (leftCayley g) (fun _ => LinearEquiv.refl _ _) L J
      (fun s i k => collapse K H (x s i k))
      (fun k => walsh K (freq b) (coords ρ k).1 • f k) := by
  simp_rw [← extract_sign ρ K (freq b)]
  exact hx.map _ (fun _ => collapse K H) (by intro i k z; rw [untwisted]; rfl)

/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem bit_multiplier (h : (2:K) ≠ 0) (a₀ a₁ : K) (x : Bits I) :
    (a₀+a₁)/2 + (a₀-a₁)/2 * walsh K e x = if dotBit e x = 0 then a₀ else a₁ := by
  have hc : dotBit e x = 0 ∨ dotBit e x = 1 :=
    (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) _
  rcases hc with he | he <;> simp [walsh,he,ZMod.val_one_eq_one_mod] <;> field_simp <;> ring

end
end PcpForPpad.Outer.Program
