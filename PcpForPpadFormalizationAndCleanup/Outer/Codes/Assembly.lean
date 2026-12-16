import PcpForPpadFormalizationAndCleanup.Outer.Codes.Comparison
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Uniform
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Choice

namespace PcpForPpad.Outer
open Walk Finset
noncomputable section

variable {V D U K X G : Type} [Field K] [AddCommGroup X] [Module K X]
  [Group G] {c : ℕ}

/-- Auxiliary. -/
def low (a : Bool) (s : Part) := if a then front s else ![true,false,true,false] s

/-- Auxiliary. -/
def turn (a : Bool) : Equiv.Perm Part :=
  if a then opposite else
    Function.Involutive.toPerm (![1,0,3,2] : Part → Part) (by intro i; fin_cases i <;> rfl)

lemma turn_low (a : Bool) (s : Part) : low a (turn a s) = !low a s := by
  cases a <;> fin_cases s <;> rfl

/-- Auxiliary. -/
def signedStep (b : Bool) (T : X ≃ₗ[K] X) := if b then T.symm else T

lemma commute_inv (A B : X ≃ₗ[K] X) (h : Function.Commute A B) :
    Function.Commute A.symm B := by
  intro x
  apply A.injective
  rw [A.apply_symm_apply,h,A.apply_symm_apply]

lemma commute_steps (a b : Bool) (A B : X ≃ₗ[K] X) (h : Function.Commute A B) :
    Function.Commute (signedStep a A) (signedStep b B) := by
  cases a <;> cases b
  · exact h
  · exact (commute_inv B A h.symm).symm
  · exact commute_inv A B h
  · exact commute_inv A B.symm (commute_inv B A h.symm).symm

/-- Auxiliary. -/
def direction (a : Bool) (P : Walk G D) (T : D → (U → K) ≃ₗ[K] (U → K))
    (L : Bool → LocalCode D K) : Direction G D U K where
  flip := turn a
  step s := if low a s then P else P.back
  pull s i := signedStep (low a s) (T i)
  code s := L (low a s)
  free := by intro i; cases a <;> fin_cases i <;> decide
  reverse := by intro i; cases a <;> fin_cases i <;> rfl
  back := by intro s i; rw [turn_low]; cases low a s <;> rfl
  undo := by intro s i; rw [turn_low]; cases low a s <;> rfl

variable (g : D → G) (T : Bool → D → (U → K) ≃ₗ[K] (U → K))
  (L : Bool → Bool → LocalCode D K)

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
def cayleySquare (ht : ∀ i j, Function.Commute (T true i) (T false j)) : Square G D U K where
  A := direction true (leftCayley g) (T true) (L true)
  B := direction false (cayley g) (T false) (L false)
  fixedA := by intro s; fin_cases s <;> rfl
  fixedB := by intro s; fin_cases s <;> rfl
  commute := by
    rintro i j ⟨s,v⟩
    fin_cases s <;> apply Prod.ext
    all_goals try rfl
    · exact mul_assoc (g i) v (g j)
    · exact mul_assoc (g i) v (g j)⁻¹
    · exact mul_assoc (g i)⁻¹ v (g j)
    · exact mul_assoc (g i)⁻¹ v (g j)⁻¹
  twists := by
    intro s i j x
    have e : low false (turn true s) = low false s := by fin_cases s <;> decide
    have e' : low true (turn false s) = low true s := by fin_cases s <;> rfl
    simp only [direction,e,e']
    exact commute_steps _ _ _ _ (ht i j) x

/-- Auxiliary. -/
def localChecks [Fintype V] [DecidableEq V] (P : Walk V D) (x : Variables c D → K)
    (a b : Bool) : LocalCode (V × D) K :=
  LocalCode.edgeCode P (star (scalarMatrix x (a,b,false))) (star (scalarMatrix x (a,b,true)))

section
variable [Fintype V] [DecidableEq V] [Fintype D] [Nonempty V] [Nonempty D]
  {P : Walk V D} {u : ℝ} (hp : P.Contracts u) (hu : 0 ≤ u)
  {x : Variables c D → K} (hc : c = Fintype.card D / 16)
  (hm : ∀ b, FullMinors (scalarMatrix x b))

include hp hu hc hm in
/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem checks_distance (a b : Bool) :
    Separated (localChecks P x a b).valid (delta u) :=
  LocalCode.edge_distance _ _ _ hp hu (star_distance _ hc (hm _)) (star_distance _ hc (hm _))

include hp hu hc hm in
/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem checks_agree (hb : u < 1/10000) (a b : Bool) :
    Agreement (localChecks P x true a) (localChecks P x false b) U
      (agreementConstant (Fintype.card D) (delta u)) :=
  agreement_edge hp hu hb (star_distance _ hc (hm _)) (star_distance _ hc (hm _))
    (checks_distance hp hu hc hm _ _)

end

/-- Auxiliary. -/
def translateSites (e : Equiv.Perm G) (A : X ≃ₗ[K] X) : (G → X) ≃ₗ[K] (G → X) where
  toFun x v := A (x (e.symm v))
  invFun x v := A.symm (x (e v))
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' x y := by ext; simp
  map_smul' t x := by ext; simp

/-- Auxiliary. -/
def transportEntry (a : Bool) (g : V × D → G)
    (T : Bool → V × D → X ≃ₗ[K] X) (b : Bool) (d : D) (v : V) :=
  if b then LinearEquiv.refl K (G → X) else
    translateSites (if a then Equiv.mulLeft (g (v,d)) else Equiv.mulRight (g (v,d))) (T a (v,d))

variable (a : V × D → G) (t : Bool → V × D → X ≃ₗ[K] X)

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem transport_commutes (h : ∀ i j, Function.Commute (t true i) (t false j))
    (b b' : Bool) (i j : D) (v w : V) :
    Function.Commute (transportEntry true a t b i v) (transportEntry false a t b' j w) := by
  cases b <;> cases b' <;> intro f
  · funext y
    change t true (v,i) (t false (w,j) (f ((a (v,i))⁻¹*y*(a (w,j))⁻¹))) =
      t false (w,j) (t true (v,i) (f ((a (v,i))⁻¹*(y*(a (w,j))⁻¹))))
    rw [mul_assoc,h]
  all_goals rfl

variable [DecidableEq V] (P : Walk V D) (par : Tag c ↪ D) (x : Variables c D → K)

/-- Auxiliary. -/
def origin (P : Walk V D) (i : D) (b : Bool) :=
  if b then (P i).symm else Equiv.refl V

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
def encoder : OuterCode ({d : D // d ∉ Set.range par} × V) (Tag c × V) K (G → X) where
  A := system true (origin P) (transportEntry true a t) par x
  B := system false (origin P) (transportEntry false a t) par x

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem compatibility (h : ∀ i j, Function.Commute (t true i) (t false j)) :
    (encoder a t P par x).A.Compatible (encoder a t P par x).B := by
  intro p i q j f
  simp only [encoder,system]
  split_ifs
  · simp only [LinearMap.smul_apply,LinearEquiv.coe_toLinearMap,map_smul]
    rw [smul_comm,transport_commutes a t h]
  all_goals simp

end
end PcpForPpad.Outer
