import PcpForPpadFormalizationAndCleanup.Outer.Codes.Twists

namespace PcpForPpad.Outer
open Finset
noncomputable section

/-- After substituting the edge equations, a symbol here is a vector over
all group sites. The systematic and parity coordinates form a disjoint sum.
Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
structure System (I P K X : Type) [Field K] [AddCommGroup X] [Module K X] where
  entry : P → I ⊕ P → Module.End K X

variable {I P K X : Type} [Field K] [AddCommGroup X] [Module K X] [Fintype I] [Fintype P]
local notation "D" => I ⊕ P

namespace System
variable (A : System I P K X)

/-- Auxiliary. -/
def check : (D → X) →ₗ[K] (P → X) where
  toFun x p := ∑ d, A.entry p d (x d)
  map_add' x y := by ext; simp [sum_add_distrib]
  map_smul' a x := by ext; simp [smul_sum]

/-- Auxiliary. -/
def parity : (P → X) →ₗ[K] (P → X) where
  toFun x p := ∑ j, A.entry p (.inr j) (x j)
  map_add' x y := by ext; simp [sum_add_distrib]
  map_smul' a x := by ext; simp [smul_sum]

/-- Auxiliary. -/
def rhs : (I → X) →ₗ[K] (P → X) where
  toFun x p := -∑ i, A.entry p (.inl i) (x i)
  map_add' x y := by ext; simp [sum_add_distrib,add_comm]
  map_smul' a x := by ext; simp [smul_sum]

/-- Auxiliary. -/
def Fits (x : I → X) (w : D → X) := A.check w = 0 ∧ ∀ i, w (.inl i) = x i

lemma check_iff (w : D → X) : A.check w = 0 ↔
    A.parity (fun j => w (.inr j)) = A.rhs (fun i => w (.inl i)) := by
  simp only [funext_iff,check,parity,rhs,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,
    Fintype.sum_sum_type]
  exact forall_congr' fun p => by rw [add_comm,eq_neg_iff_add_eq_zero]

variable (h : Function.Bijective A.parity)

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def extend (h : Function.Bijective A.parity) : (I → X) →ₗ[K] (D → X) where
  toFun x := Sum.elim x ((LinearEquiv.ofBijective A.parity h).symm (A.rhs x))
  map_add' x y := by funext i; cases i <;> simp
  map_smul' a x := by funext i; cases i <;> simp

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem fits (x : I → X) : A.Fits x (A.extend h x) := by
  refine ⟨(A.check_iff _).mpr ?_, fun _ => rfl⟩
  exact (LinearEquiv.ofBijective A.parity h).apply_symm_apply _

include h in
/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem unique {x : I → X} {w z : D → X} (hw : A.Fits x w) (hz : A.Fits x z) : w = z := by
  have he : (fun i => w (.inl i)) = fun i => z (.inl i) :=
    funext fun i => (hw.2 i).trans (hz.2 i).symm
  have hp := h.1 (((A.check_iff w).mp hw.1).trans
    ((congrArg A.rhs he).trans ((A.check_iff z).mp hz.1).symm))
  funext i
  cases i with
  | inl i => exact congrFun he i
  | inr j => exact congrFun hp j

/-- Auxiliary. -/
def Compatible (B : System I P K X) :=
  ∀ p i q j, Function.Commute (A.entry p i) (B.entry q j)

omit [Fintype I] [Fintype P] in
lemma Compatible.symm {A B : System I P K X} (h : A.Compatible B) : B.Compatible A :=
  fun p i q j => (h q j p i).symm

/-- An entire row of the other syndrome vanishes by uniqueness with
zero systematic data. This avoids expanding the inverse parity matrix.
Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem preserve (B : System I P K X) (hc : A.Compatible B)
    (u : I → D → X) (hu : ∀ i, B.check (u i) = 0) (a : D) :
    B.check (fun j => A.extend h (fun i => u i j) a) = 0 := by
  let w := fun i j => A.extend h (fun k => u k j) i
  have hw (j) : A.check (fun i => w i j) = 0 := (A.fits h _).1
  funext q
  let z := fun i => B.check (w i) q
  have hz : A.Fits 0 z := by
    constructor
    · funext p
      change (∑ i, A.entry p i (∑ j, B.entry q j (w i j))) = 0
      simp only [map_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      simp_rw [fun i => hc p i q j (w i j)]
      rw [← map_sum, show (∑ i, A.entry p i (w i j)) = 0 from congrFun (hw j) p,map_zero]
    · intro i
      exact congrFun (hu i) q
  exact congrFun (A.unique h hz (z := 0) ⟨map_zero _,fun _ => rfl⟩) a

omit [Fintype I] in
/-- Parity inversion restricts to any common invariant frequency space.
Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem restrict_inverse [FiniteDimensional K X] (W : Submodule K X)
    (inv : ∀ p j x, x ∈ W → A.entry p (.inr j) x ∈ W)
    (y : P → X) (hy : ∀ p, y p ∈ W) :
    ∀ p, (LinearEquiv.ofBijective A.parity h).symm y p ∈ W := by
  let S := Submodule.pi (Set.univ : Set P) (fun _ => W)
  have hs : ∀ x ∈ S, A.parity x ∈ S := by
    intro x hx p _
    exact W.sum_mem fun j _ => inv p j _ (hx j (Set.mem_univ _))
  have hi : Function.Injective (A.parity.restrict hs) := by
    intro x z he
    exact Subtype.ext (h.1 (congrArg Subtype.val he))
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective hi ⟨y,fun p _ => hy p⟩
  have he : (LinearEquiv.ofBijective A.parity h).symm y = z.val := by
    apply h.1
    exact ((LinearEquiv.ofBijective A.parity h).apply_symm_apply y).trans
      (congrArg Subtype.val hz).symm
  rw [he]
  exact fun p => z.property p (Set.mem_univ _)

end System

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
structure OuterCode (I P K X : Type) [Field K] [AddCommGroup X] [Module K X] where
  A : System I P K X
  B : System I P K X

namespace OuterCode

variable (E : OuterCode I P K X)

/-- Auxiliary. -/
def Full (w : D → D → X) :=
  (∀ i, E.B.check (w i) = 0) ∧ ∀ j, E.A.check (fun i => w i j) = 0

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def OuterCodeLaws := Function.Bijective E.A.parity ∧ Function.Bijective E.B.parity ∧
  E.A.Compatible E.B

variable (h : E.OuterCodeLaws)

/-- Auxiliary. -/
def fill (h : E.OuterCodeLaws) (x : I → I → X) (a b : D) :=
  E.A.extend h.1 (fun i => E.B.extend h.2.1 (x i) b) a

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem full (x : I → I → X) : E.Full (E.fill h x) :=
  ⟨E.A.preserve h.1 E.B h.2.2 _ (fun i => (E.B.fits h.2.1 (x i)).1),
    fun _ => (E.A.fits h.1 _).1⟩

include h in
/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem unique {w z : D → D → X} (hw : E.Full w) (hz : E.Full z)
    (he : ∀ i j, w (.inl i) (.inl j) = z (.inl i) (.inl j)) : w = z := by
  have row (i : I) := E.B.unique h.2.1 ⟨hw.1 (.inl i),he i⟩ ⟨hz.1 (.inl i),fun _ => rfl⟩
  funext i j
  exact congrFun (E.A.unique h.1 ⟨hw.2 j,fun a => congrFun (row a) j⟩
    ⟨hz.2 j,fun _ => rfl⟩) i

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem orders (x : I → I → X) :
    E.fill h x = fun a b => E.B.extend h.2.1
      (fun j => E.A.extend h.1 (fun i => x i j) a) b := by
  refine E.unique h (E.full h x) ?_ ?_
  case refine_2 => intro i j; rfl
  exact ⟨fun _ => (E.B.fits h.2.1 _).1, E.B.preserve h.2.1 E.A h.2.2.symm _
    (fun j => (E.A.fits h.1 (fun i => x i j)).1)⟩

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def encode (h : E.OuterCodeLaws) : X →ₗ[K] (D → D → X) where
  toFun x := E.fill h (fun _ _ => x)
  map_add' x y := by
    funext i j
    simp only [fill,Pi.add_apply]
    rw [show (fun _ : I => x+y) = (fun _ => x) + (fun _ => y) from rfl,map_add]
    exact congrFun (map_add (E.A.extend h.1) (fun _ => E.B.extend h.2.1 (fun _ => x) j)
      (fun _ => E.B.extend h.2.1 (fun _ => y) j)) i
  map_smul' a x := by
    funext i j
    simp only [fill,Pi.smul_apply,RingHom.id_apply]
    rw [show (fun _ : I => a • x) = a • (fun _ => x) from rfl,map_smul]
    exact congrFun (map_smul (E.A.extend h.1) a (fun _ => E.B.extend h.2.1 (fun _ => x) j)) i

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem injective [Nonempty I] : Function.Injective (E.encode h) := by
  intro x y he
  obtain ⟨i⟩ := ‹Nonempty I›
  exact congrFun (congrFun he (.inl i)) (.inl i)


/-- Comparing whole systematic columns needs only the shared axis.
Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem comparison [Nonempty I] (w : D → D → X) (x y : X)
    (valid : ∀ j : I, E.A.check (fun i => w i (.inl j)) = 0)
    (payload : ∀ i j, w (.inl i) (.inl j) = x) :
    (∀ j : I, (fun i => w i (.inl j)) = fun i => E.encode h y i (.inl j)) ↔ x = y := by
  constructor
  · intro he
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (payload i i).symm.trans (congrFun (he i) (.inl i))
  · rintro rfl j
    apply E.A.unique h.1 (x := fun _ => x)
    · exact ⟨valid _,fun i => payload i j⟩
    · exact ⟨(E.full h (fun _ _ => x)).2 _,fun _ => rfl⟩

/-- Paper: `lem:outer-systematic`.

[Final Version, Systematic extension, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem duplicated (w : D → D → X) (hw : E.Full w) (x : X) :
    w = E.encode h x ↔ ∀ i j, w (.inl i) (.inl j) = x := by
  constructor
  · rintro rfl i j; rfl
  · intro he
    exact E.unique h hw (E.full h (fun _ _ => x)) he

end OuterCode
end
end PcpForPpad.Outer
