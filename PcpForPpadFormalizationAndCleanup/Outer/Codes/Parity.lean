import PcpForPpadFormalizationAndCleanup.Outer.Codes.Determinants
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Local

namespace PcpForPpad.Outer
open Finset
noncomputable section

/-- Auxiliary. -/
abbrev Tag (c : ℕ) := Bool × Bool × Fin c

/-- Auxiliary. -/
abbrev Variables (c : ℕ) (D : Type) := Bool × Tag c × D

/-- Auxiliary. -/
abbrev Minors (c : ℕ) (D : Type) := (Bool × Bool × Bool) × {s : Finset D // s.card = c}

variable {c : ℕ} {D V K X : Type} [Field K]

/-- Auxiliary. -/
def scalarMatrix (x : Variables c D → K) (b : Bool × Bool × Bool) : Matrix (Fin c) D K :=
  Matrix.of fun i j => x (b.1,(b.2.1,b.2.2,i),j)

/-- Auxiliary. -/
def columns (s : {s : Finset D // s.card = c}) : Fin c ≃ s.val :=
  (Fintype.equivFinOfCardEq (by simpa using s.property)).symm

/-- Auxiliary. -/
def minorFamily (f : Minors c D) :
    (Variables c D → K) →ₗ[K] Matrix (Fin c) (Fin c) K where
  toFun x := (scalarMatrix x f.1).submatrix id (fun i => (columns f.2 i).val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma minor_witness [DecidableEq D] (f : Minors c D) :
    ∃ x : Variables c D → K, Function.Injective (minorFamily f x).mulVec := by
  let x := fun v : Variables c D => if (columns f.2 v.2.1.2.2).val = v.2.2 then (1:K) else 0
  have he : minorFamily f x = 1 := by
    ext i j
    simp [minorFamily,scalarMatrix,x,Matrix.one_apply]
  exact ⟨x,by rw [he]; simp [Function.Injective]⟩

lemma all_minors [DecidableEq D] (x : Variables c D → K)
    (h : ∀ f, Function.Injective (minorFamily f x).mulVec) (b) :
    FullMinors (scalarMatrix x b) := by
  intro j
  let s : {s : Finset D // s.card = c} := ⟨univ.map j,by simp⟩
  let k := fun i => (columns s).symm ⟨j i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hk : Function.Injective k := by
    intro i l he
    exact j.injective (congrArg Subtype.val ((columns s).symm.injective he))
  have hi := (Matrix.mulVec_injective_iff.mp (h (b,s))).comp k hk
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit,
    Matrix.mulVec_injective_iff]
  have he : (minorFamily (b,s) x).col ∘ k = ((scalarMatrix x b).submatrix id j).col := by
    funext i l
    change scalarMatrix x b l (columns s (k i)).val = scalarMatrix x b l (j i)
    simp [k]
  rwa [he] at hi

variable [AddCommGroup X] [Module K X] [DecidableEq V]

/-- At each star the permutation locates the originating edge. Transport
incorporates the part-one shift and twist on the vector of all group sites.
Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def system (a : Bool) (labels : D → Bool → Equiv.Perm V)
    (τ : Bool → D → V → X ≃ₗ[K] X) (par : Tag c ↪ D) (x : Variables c D → K) :
    System ({d : D // d ∉ Set.range par} × V) (Tag c × V) K X where
  entry p d :=
    let j := Sum.elim (fun i => (i.1.val,i.2)) (fun i => (par i.1,i.2)) d
    if labels j.1 p.1.2.1 p.2 = j.2 then
      x (a,p.1,j.1) • (τ p.1.1 j.1 j.2).toLinearMap else 0

variable [Fintype V] (a : Bool) (labels : D → Bool → Equiv.Perm V)
  (τ : Bool → D → V → X ≃ₗ[K] X) (par : Tag c ↪ D)

/-- Auxiliary. -/
def parityFamily : (Variables c D → K) →ₗ[K] Module.End K (Tag c × V → X) where
  toFun x := (system a labels τ par x).parity
  map_add' x y := by
    apply LinearMap.ext
    intro z
    funext p
    simp only [System.parity,system,Sum.elim_inr,LinearMap.coe_mk,AddHom.coe_mk,
      LinearMap.add_apply,Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : labels (par i.1) p.1.2.1 p.2 = i.2 <;> simp [h,add_smul]
  map_smul' b x := by
    apply LinearMap.ext
    intro z
    funext p
    simp only [System.parity,system,Sum.elim_inr,LinearMap.coe_mk,AddHom.coe_mk,
      RingHom.id_apply,LinearMap.smul_apply,Pi.smul_apply,smul_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : labels (par i.1) p.1.2.1 p.2 = i.2 <;> simp [h,mul_smul]

/-- Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem selector [DecidableEq D] :
    ∃ x, Function.Bijective (parityFamily a labels τ par x) := by
  let x := fun v : Variables c D => if par v.2.1 = v.2.2 then (1:K) else 0
  have eq (z : Tag c × V → X) (t : Tag c) (v : V) :
      parityFamily a labels τ par x z (t,v) =
        τ t.1 (par t) (labels (par t) t.2.1 v) (z (t,labels (par t) t.2.1 v)) := by
    simp only [parityFamily,System.parity,system,LinearMap.coe_mk,AddHom.coe_mk,
      Sum.elim_inr,x]
    rw [Fintype.sum_prod_type,sum_eq_single t]
    · rw [sum_eq_single (labels (par t) t.2.1 v)]
      · simp
      · intro w _ hw; simp [Ne.symm hw]
      · simp
    · intro u _ hu
      apply sum_eq_zero
      intro w _
      simp [par.injective.eq_iff,Ne.symm hu]
    · simp
  refine ⟨x,?_,?_⟩
  · intro z w h
    funext ⟨t,v⟩
    have e := congrFun h (t,(labels (par t) t.2.1).symm v)
    simpa [eq] using e
  · intro z
    refine ⟨fun p => (τ p.1.1 (par p.1) p.2).symm
      (z (p.1,(labels (par p.1) p.1.2.1).symm p.2)),?_⟩
    funext ⟨t,v⟩
    simp [eq]


section
variable {σ Y : Type} [AddCommGroup Y] [Module K Y]

/-- Auxiliary. -/
def scalarize (b : Module.Basis (Fin (Module.finrank K Y)) K Y) (L : (σ → K) →ₗ[K] Module.End K Y) :=
  (LinearMap.toMatrixAlgEquiv b).toLinearMap.comp L

lemma scalarize_iff (b : Module.Basis (Fin (Module.finrank K Y)) K Y)
    (L : (σ → K) →ₗ[K] Module.End K Y) (x : σ → K) :
    Function.Injective (scalarize b L x).mulVec ↔ Function.Bijective (L x) := by
  let e := LinearMap.toMatrixAlgEquiv b
  rw [Matrix.mulVec_injective_iff_isUnit, ← Module.End.isUnit_iff]
  change IsUnit (e (L x)) ↔ _
  exact ⟨fun h => by simpa only [e.symm_apply_apply] using h.map e.symm,fun h => h.map e⟩

end

end
end PcpForPpad.Outer
