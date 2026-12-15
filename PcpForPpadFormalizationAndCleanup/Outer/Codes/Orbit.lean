import PcpForPpadFormalizationAndCleanup.Outer.Codes.Assembly

namespace PcpForPpad.Outer
open Finset
noncomputable section

variable {H I X : Type} [Group H] [Fintype I] [Fintype H]
  (ρ : H →* Equiv.Perm I) (K : Type) [Field K] [AddCommGroup X] [Module K X]
  (ν : Bits I)

/-- Indexing by group elements permits repeated frequencies and avoids
a choice of representatives for the orbit.
Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def synthesis : (H → H → X) →ₗ[K] (Gamma ρ → X) where
  toFun x k := ∑ u, walsh K (shift ρ u ν) (coords ρ k).1 • x u k.right
  map_add' x y := by funext k; simp [smul_add,sum_add_distrib]
  map_smul' t x := by funext k; simp [smul_sum,smul_comm t]

/-- Auxiliary. -/
abbrev frequencySpace (X : Type) [AddCommGroup X] [Module K X] :=
  LinearMap.range (synthesis ρ K (X := X) ν)

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem frequency_size [FiniteDimensional K X] {P : Type} [Fintype P]
    (hd : Module.finrank K X ≤ Fintype.card H ^ 2) :
    Module.finrank K (P → frequencySpace ρ K ν X) ≤ Fintype.card P * Fintype.card H ^ 4 := by
  have h := (synthesis ρ K (X := X) ν).finrank_range_le
  simp only [Module.finrank_pi_fintype,sum_const,card_univ,smul_eq_mul] at h ⊢
  apply Nat.mul_le_mul_left
  exact h.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)).trans_eq (by ring))

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem frequency_left (a : Gamma ρ) (T : X ≃ₗ[K] X)
    {f : Gamma ρ → X} (hf : f ∈ frequencySpace ρ K ν X) :
    translateSites (Equiv.mulLeft a) T f ∈ frequencySpace ρ K ν X := by
  obtain ⟨x,rfl⟩ := hf
  refine ⟨fun u v => walsh K (shift ρ u ν) (shift ρ v⁻¹ (coords ρ a⁻¹).1) •
    T (x u ((a⁻¹).right*v)),?_⟩
  funext k
  change _ = T (synthesis ρ K ν x (a⁻¹*k))
  simp only [synthesis,LinearMap.coe_mk,AddHom.coe_mk,left_move,walsh_add,map_sum,map_smul,
    mul_smul]
  rfl

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem frequency_right (a : Gamma ρ) (T : X ≃ₗ[K] X)
    {f : Gamma ρ → X} (hf : f ∈ frequencySpace ρ K ν X) :
    translateSites (Equiv.mulRight a) T f ∈ frequencySpace ρ K ν X := by
  obtain ⟨x,rfl⟩ := hf
  let b := a⁻¹
  refine ⟨fun u v => walsh K (shift ρ u ν) b.left.toAdd •
    T (x (b.right⁻¹*u) (v*b.right)),?_⟩
  funext k
  change _ = T (synthesis ρ K ν x (k*b))
  simp only [synthesis,LinearMap.coe_mk,AddHom.coe_mk,right_move,walsh_shift ρ,inv_inv,
    ← shift_mul,walsh_add,map_sum,map_smul,mul_smul]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft b.right)
  intro u
  simp

variable {V D : Type} [Fintype V] [DecidableEq V] {c : ℕ}
  (a : V × D → Gamma ρ) (t : Bool → V × D → X ≃ₗ[K] X)
  (P : Walk V D) (par : Tag c ↪ D) (x : Variables c D → K)

omit [Fintype V] [DecidableEq V] in
lemma entry_preserves (b s : Bool) (i : D) (v : V) (f : Gamma ρ → X)
    (hf : f ∈ frequencySpace ρ K ν X) :
    transportEntry b a t s i v f ∈ frequencySpace ρ K ν X := by
  cases s
  · cases b
    · exact frequency_right ρ K ν (a (v,i)) (t false (v,i)) hf
    · exact frequency_left ρ K ν (a (v,i)) (t true (v,i)) hf
  · exact hf

/-- The actual parity inverse for either direction restricts to each
frequency block, for any slot dimension.
Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem orbit_solve [FiniteDimensional K X] [DecidableEq I] (b : Bool)
    (h : Function.Bijective (system b (origin P) (transportEntry b a t) par x).parity)
    (y : Tag c × V → Gamma ρ → X) (hy : ∀ p, y p ∈ frequencySpace ρ K ν X) :
    ∀ p, (LinearEquiv.ofBijective
      (system b (origin P) (transportEntry b a t) par x).parity h).symm y p ∈
        frequencySpace ρ K ν X := by
  apply System.restrict_inverse _ h _ _ y hy
  intro p j f hf
  simp only [system]
  split_ifs
  · rw [LinearMap.smul_apply]
    apply Submodule.smul_mem
    exact entry_preserves ρ K ν a t b p.1.1 (par j.1) j.2 f hf
  · exact Submodule.zero_mem _

end
end PcpForPpad.Outer
