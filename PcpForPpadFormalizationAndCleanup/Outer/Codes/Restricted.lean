import PcpForPpadFormalizationAndCleanup.Outer.Codes.Orbit

namespace PcpForPpad.Outer
open Charged Finset
open scoped Matrix
noncomputable section

variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]
  {n : ℕ} (b : Module.Basis (Fin n) K X) (F : X →ₗ[K] X)

/-- Auxiliary. -/
def scalarRows (y : X) : List (Row K n) :=
  List.ofFn fun i => (LinearMap.toMatrix b b F i,b.repr y i)

lemma scalarRows_iff (y x : X) :
    solves (scalarRows b F y) (b.equivFun x) ↔ F x = y := by
  have he : LinearMap.toMatrix b b F *ᵥ b.equivFun x = b.equivFun (F x) :=
    LinearMap.toMatrix_mulVec_repr b b F x
  simp only [solves,scalarRows,List.mem_ofFn,forall_exists_index]
  constructor
  · intro h
    apply b.equivFun.injective
    rw [← he]
    exact funext fun i => sub_eq_zero.mp (h _ i rfl)
  · rintro rfl _ i rfl
    exact sub_eq_zero.mpr (congrFun he i)

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem solve_linear [DecidableEq K] (h : Function.Bijective F) (B : ℕ) (y : X) :
    let run := solve B (scalarRows b F y)
    run.ret = some (b.equivFun ((LinearEquiv.ofBijective F h).symm y)) ∧
    run.time ≤ 8*B*(n+1)*n^2 + 4*B*n*(n+1) := by
  let z := (LinearEquiv.ofBijective F h).symm y
  have hz : F z = y := (LinearEquiv.ofBijective F h).apply_symm_apply y
  obtain ⟨hs,hv,ht⟩ := solve_spec B (scalarRows b F y)
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (hs.mpr ⟨b.equivFun z,
    (scalarRows_iff b F y z).mpr hz⟩)
  obtain ⟨x,rfl⟩ := b.equivFun.surjective u
  have he := h.1 (((scalarRows_iff b F _ _).mp (hv _ hu)).trans hz.symm)
  rw [he] at hu
  exact ⟨hu,by simpa [scalarRows] using ht⟩

variable {H I V D : Type} [Group H] [Fintype I] [Fintype H]
  (ρ : H →* Equiv.Perm I) (ν : Bits I)
  [Fintype V] [DecidableEq V] {c : ℕ} (a : V × D → Gamma ρ)
  (t : Bool → V × D → X ≃ₗ[K] X) (P : Walk V D) (par : Tag c ↪ D) (x : Variables c D → K)
  (d : Bool)

local notation "W" => (frequencySpace ρ K ν X)
local notation "M" => (System.parity (system d (origin P) (transportEntry d a t) par x))

/-- Auxiliary. -/
def injectBlock (c : ℕ) : (Tag c × V → W) →ₗ[K] (Tag c × V → Gamma ρ → X) where
  toFun z p := (z p).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def restrictedParity : (Tag c × V → W) →ₗ[K] (Tag c × V → W) :=
  LinearMap.pi fun p =>
    ((LinearMap.proj p).comp ((M).comp (injectBlock ρ ν c))).codRestrict W (by
      intro z
      apply Submodule.sum_mem
      intro j _
      simp only [system]
      split_ifs
      · rw [LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (entry_preserves ρ K ν a t d p.1.1 (par j.1) j.2 _ (z j).2)
      · exact Submodule.zero_mem _)

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem restricted_bijective [FiniteDimensional K X] (h : Function.Bijective M) :
    Function.Bijective (restrictedParity ρ ν a t P par x d) := by
  suffices hi : Function.Injective (restrictedParity ρ ν a t P par x d) from
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  intro u v he
  have eq : M (injectBlock ρ ν c u) = M (injectBlock ρ ν c v) :=
    funext fun p => congrArg Subtype.val (congrFun he p)
  exact funext fun p => Subtype.ext (congrFun (h.1 eq) p)

end
end PcpForPpad.Outer
