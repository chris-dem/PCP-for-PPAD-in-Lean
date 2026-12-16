import PcpForPpadFormalizationAndCleanup.FiniteDifference

namespace PcpForPpad.Outer.Evolution
open Finset
variable {B X Y A : Type} [AddCommGroup B] [AddCommGroup X] [AddCommGroup Y]

/-- Auxiliary. -/
def diff (h : B) (f : B → X) := fun b => f (b+h) - f b

/-- Difference degree is independent of coordinates and the choice of alphabet.
Paper: `lem:tuple-closure`.

[Final Version, Tuple differences, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
def Degree : ℕ → (B → X) → Prop
  | 0, f => ∀ h, diff h f = 0
  | d+1, f => ∀ h, Degree d (diff h f)

variable {d : ℕ} {f : B → X}

/-- Paper: `lem:tuple-closure`.

[Final Version, Tuple differences, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem Degree.map (hf : Degree d f) (L : X →+ Y) : Degree d (L ∘ f) := by
  have he (h : B) (g : B → X) : diff h (L ∘ g) = L ∘ diff h g := by
    funext b
    simp [diff]
  induction d generalizing f with
  | zero =>
    rw [Degree] at hf ⊢
    intro h
    rw [he,hf]
    funext b; exact map_zero _
  | succ d ih =>
    rw [Degree] at hf ⊢
    intro h
    rw [he]
    exact ih (hf h)

/-- Paper: `lem:tuple-closure`.

[Final Version, Tuple differences, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem tuple {U : A → Type} [∀ i, AddCommGroup (U i)]
    (F : (i : A) → B → U i) (h : ∀ i, Degree d (F i)) :
    Degree d (fun b i => F i b) := by
  induction d generalizing F with
  | zero =>
    rw [Degree]
    intro t
    funext b i
    exact congrFun (h i t) b
  | succ d ih =>
    rw [Degree]
    intro t
    exact ih (fun i => diff t (F i)) fun i => h i t

/-- Paper: `lem:tuple-closure`.

[Final Version, Tuple differences, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem sum_degree (S : Finset A) (F : A → B → X) (h : ∀ i ∈ S, Degree d (F i)) :
    Degree d (fun b => ∑ i ∈ S, F i b) := by
  induction d generalizing F with
  | zero =>
    rw [Degree]
    intro t
    funext b
    simp only [diff,← sum_sub_distrib,Pi.zero_apply]
    apply sum_eq_zero
    exact fun i hi => congrFun (h i hi t) b
  | succ d ih =>
    rw [Degree]
    intro t
    unfold diff
    simpa only [diff,← sum_sub_distrib] using
      ih (fun i => diff t (F i)) (fun i hi => h i hi t)

variable {R : Type} [CommRing R] [DecidableEq A]

/-- Every variable occurrence is counted separately. Public factors may be
absorbed in a fixed multiplication map.
Paper: `lem:tuple-closure`.

[Final Version, Tuple differences, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem occurrence_degree (L : A → B → R) (c : A → B → R)
    (ha : ∀ i b t, L i (b+t) = L i b + c i t) (S : Finset A) (hs : S.card ≤ d) :
    Degree d (fun b => ∏ i ∈ S, L i b) := by
  induction d generalizing S with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp (by omega)
    rw [Degree]
    intro t
    funext b
    simp [diff,he]
  | succ d ih =>
    rw [Degree]
    intro t
    have he : diff t (fun b => ∏ i ∈ S, L i b) =
        fun b => ∑ U ∈ S.powerset.erase ∅, (∏ i ∈ S \ U, L i b) * ∏ i ∈ U, c i t := by
      funext b
      simp only [diff,ha]
      exact prod_add_sub_prod S (fun i => L i b) (fun i => c i t)
    rw [he]
    apply sum_degree
    intro U hu
    obtain ⟨hne,hsub⟩ := mem_erase.mp hu
    have hb : (S \ U).card ≤ d := by
      rw [card_sdiff_of_subset (mem_powerset.mp hsub)]
      have := card_pos.mpr (ne_empty_iff_nonempty.mp hne)
      omega
    exact (ih _ hb).map (AddMonoidHom.mulRight (∏ i ∈ U, c i t))

end PcpForPpad.Outer.Evolution
