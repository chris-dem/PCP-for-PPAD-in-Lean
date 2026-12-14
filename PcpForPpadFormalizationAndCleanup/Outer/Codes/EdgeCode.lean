import PcpForPpadFormalizationAndCleanup.Outer.Codes.Local

namespace PcpForPpad.Outer
open Walk Finset
noncomputable section

variable {V D K U : Type} [Fintype V] [Fintype D] [Field K]

namespace LocalCode

/-- Auxiliary. -/
def space (C : LocalCode D K) (U : Type) : Submodule K (D → U → K) where
  carrier := {x | C.joint x}
  zero_mem' := by intro _ _ _; simp
  add_mem' {x y} hx hy := by
    intro u c hc
    simp [mul_add,sum_add_distrib,hx u c hc,hy u c hc]
  smul_mem' a x hx := by
    intro u c hc
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,← Finset.mul_sum,hx u c hc,mul_zero]

/-- Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem lift_rows (C : LocalCode D K) {δ : ℝ} (hd : Separated C.valid δ)
    (T : Set D) (ht : density Tᶜ < δ) :
    ∃ Q : (D → U → K) →ₗ[K] (D → U → K),
      (∀ x, C.joint (Q x)) ∧ ∀ x y, C.joint y → Set.EqOn x y T → Q x = y := by
  let S := C.space U
  let R : (D → U → K) →ₗ[K] (T → U → K) :=
    { toFun := fun x j => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective (R.comp S.subtype) := by
    intro x y he
    exact Subtype.ext (puncture (joint_distance hd) ht x.property y.property
      (fun i h => congrFun he ⟨i,h⟩))
  obtain ⟨L,hL⟩ := (R.comp S.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨S.subtype.comp (L.comp R),fun x => (L (R x)).property,fun x y hy he => ?_⟩
  have eq : R x = R y := funext fun j => he j.property
  change (L (R x)).val = y
  rw [eq]
  exact congrArg Subtype.val (LinearMap.congr_fun hL ⟨y,hy⟩)

omit [Fintype V] in
lemma preserve (C : LocalCode D K) (x : D → V → U → K)
    (hx : ∀ j, C.joint fun i => x i j)
    (Q : (V → U → K) →ₗ[K] (V → U → K)) (j : V) :
    C.joint fun i => Q (x i) j := by
  intro u c hc
  have he : (∑ i, c i • x i) = 0 := by
    funext a b
    simpa [sum_apply] using hx a b c hc
  have hz := congrArg Q he
  rw [map_sum,map_zero] at hz
  simpa [sum_apply] using congrFun (congrFun hz j) u

variable [DecidableEq V] (P : Walk V D) (A B : LocalCode D K)

/-- Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
def edgeCode : LocalCode (V × D) K where
  checks := univ.toList.flatMap fun v =>
    (A.checks.map fun c e => if e.1 = v then c e.2 else 0) ++
    (B.checks.map fun c e => if P e.2 e.1 = v then c e.2 else 0)

/-- Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem edge_valid (x : V × D → K) :
    (edgeCode P A B).valid x ↔ bothStars P A.valid B.valid x := by
  have left (c : D → K) (v : V) :
      (∑ e : V × D, (if e.1 = v then c e.2 else 0)*x e) = ∑ i, c i*x (v,i) := by
    rw [Fintype.sum_prod_type,sum_comm]; simp [ite_mul]
  have right (c : D → K) (v : V) :
      (∑ e : V × D, (if P e.2 e.1 = v then c e.2 else 0)*x e) =
      ∑ i, c i*x ((P i).symm v,i) := by
    rw [Fintype.sum_prod_type,sum_comm]; simp [ite_mul,← Equiv.eq_symm_apply]
  simp only [valid,edgeCode,List.forall_mem_flatMap,List.forall_mem_append,
    List.forall_mem_map,left,right,mem_toList,mem_univ,forall_const,bothStars,forall_and]

/-- Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem edge_joint (x : V × D → U → K) :
    (edgeCode P A B).joint x ↔ bothStars P A.joint B.joint x := by
  simp only [joint,edge_valid,bothStars,forall_and]
  exact and_congr (forall_comm) (forall_comm)

/-- Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem edge_distance [Nonempty V] [Nonempty D] {l : ℝ} (hp : P.Contracts l) (hl : 0 ≤ l)
    (ha : Separated A.valid (1/16)) (hb : Separated B.valid (1/16)) :
    Separated (edgeCode P A B).valid (delta l) := by
  intro x y hx hy
  exact whole_distance hp hl (by norm_num) ha hb _ _
    ((edge_valid ..).mp hx) ((edge_valid ..).mp hy)

end LocalCode
end
end PcpForPpad.Outer
