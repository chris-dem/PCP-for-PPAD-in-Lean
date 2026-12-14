import PcpForPpadFormalizationAndCleanup.Cited

namespace PcpForPpad.Outer
open Matrix MatrixGroups
noncomputable section

/-- Auxiliary. -/
abbrev Point (p : ℕ) [Fact p.Prime] := Projectivization (ZMod p) (Fin 2 → ZMod p)

/-- Auxiliary. -/
abbrev Factor (p : ℕ) [Fact p.Prime] := PGL(2, ZMod p)

variable (p : ℕ) [Fact p.Prime]

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem point_count : Nat.card (Point p) = p + 1 := by
  rw [Projectivization.card_of_finrank_two _ _ (by simp), Nat.card_zmod]

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem factor_count : Nat.card (Factor p) = p * (p^2-1) := by
  have hi : Function.Injective (GeneralLinearGroup.scalar (Fin 2) (R := ZMod p)) := by
    intro x y he
    apply Units.ext
    simpa [GeneralLinearGroup.scalar] using
      congrArg (fun A : GL (Fin 2) (ZMod p) => A.val 0 0) he
  have hc : Nat.card ↥(Subgroup.center (GL (Fin 2) (ZMod p))) = p-1 := by
    rw [GeneralLinearGroup.center_eq_range_scalar,
      ← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv, Nat.card_units, Nat.card_zmod]
  have h := (Subgroup.center (GL (Fin 2) (ZMod p))).card_mul_index
  rw [Subgroup.index_eq_card, hc, card_GL_field, Fin.prod_univ_two, ZMod.card] at h
  have hp := (Fact.out : p.Prime).two_le
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p-1 by omega)
  refine h.trans ?_
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  rw [pow_two, ← Nat.mul_sub_one]
  ring

/-- Multiplication by a generator in the quadratic extension induces a single cycle.
Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem rotation : ∃ R : Factor p, ∀ x y : Point p, ∃ n : ℕ, R^n • x = y := by
  let K := GaloisField p 2
  let e : (Fin 2 → ZMod p) ≃ₗ[ZMod p] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [GaloisField.finrank p (by decide)]; simp)
  obtain ⟨z,hz⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  let L := e.trans (((Units.mulLeftLinearEquiv (ZMod p) K) z).trans e.symm)
  let φ := GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Fin 2 → ZMod p))
  let g := φ.symm L
  have step (v : Fin 2 → ZMod p) : e (g • v) = z.val * e v := by
    change e ((φ g) v) = _
    rw [show φ g = L from φ.apply_symm_apply L]
    exact e.apply_symm_apply _
  have act (v : Fin 2 → ZMod p) (n : ℕ) : e (g^n • v) = z.val^n * e v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, step, ih, pow_succ', mul_assoc]
  refine ⟨ProjGenLinGroup.mk g, ?_⟩
  refine Projectivization.ind fun v hv => Projectivization.ind fun w hw => ?_
  have hv' : e v ≠ 0 := by simpa
    using hv
  have hw' : e w ≠ 0 := by simpa using hw
  obtain ⟨n,hn⟩ := hz (Units.mk0 (e w / e v) (div_ne_zero hw' hv'))
  have hn' : z.val^n = e w / e v := by simpa using congrArg Units.val hn
  have eq : g^n • v = w := e.injective (by rw [act,hn',div_mul_cancel₀ _ hv'])
  refine ⟨n, ?_⟩
  rw [← map_pow, Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul,eq]⟩

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
structure IndexGroup (r : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  pa : Fact a.Prime
  pb : Fact b.Prime
  pc : Fact c.Prime
  size : a+b+c+3 = r

attribute [instance] IndexGroup.pa IndexGroup.pb IndexGroup.pc

variable {r : ℕ} (G : IndexGroup r)

/-- Auxiliary. -/
abbrev IndexGroup.Bit := Point G.a ⊕ Point G.b ⊕ Point G.c

/-- Auxiliary. -/
abbrev IndexGroup.H := Factor G.a × Factor G.b × Factor G.c

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
def IndexGroup.perm : G.H →* Equiv.Perm G.Bit where
  toFun u := Equiv.sumCongr (MulAction.toPerm u.1)
    (Equiv.sumCongr (MulAction.toPerm u.2.1) (MulAction.toPerm u.2.2))
  map_one' := by ext (x|x|x) <;> simp
  map_mul' u v := by ext (x|x|x) <;> simp [mul_smul]

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem IndexGroup.sizes : Nat.card G.Bit = r ∧ Nat.card G.H ≤ r^9 := by
  have hs := G.size
  constructor
  · simp only [Bit, Nat.card_sum, point_count]; omega
  · simp only [H, Nat.card_prod, factor_count]
    have bound (a : ℕ) (h : a ≤ r) : a * (a^2-1) ≤ r^3 :=
      (Nat.mul_le_mul h ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h 2))).trans_eq (by ring)
    exact (Nat.mul_le_mul (bound G.a (by omega))
      (Nat.mul_le_mul (bound G.b (by omega)) (bound G.c (by omega)))).trans_eq (by ring)

end
end PcpForPpad.Outer
