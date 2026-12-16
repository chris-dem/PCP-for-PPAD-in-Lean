import PcpForPpadFormalizationAndCleanup.Outer.Programs.Queries
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Orders

namespace PcpForPpad.Outer.Program
open Walk
noncomputable section
open scoped Classical

variable {X I H : Type} [Group H]

/-- Shorten the first visit by deleting a repeated subpath. -/
lemma first_visit [Fintype X] (g : Equiv.Perm X) (x y : X)
    (h : ∃ t : ℕ, (g^t) x = y) : ∃ t < Fintype.card X, (g^t) x = y := by
  let m := Nat.find h
  have hm : (g^m) x = y := Nat.find_spec h
  have no (i j : Fin (m+1)) (hij : i < j) (he : (g^i.val) x = (g^j.val) x) : False := by
    apply Nat.find_min h (show m-j.val+i.val < m by omega)
    rw [pow_add,Equiv.Perm.mul_apply,he,← Equiv.Perm.mul_apply,← pow_add,
      Nat.sub_add_cancel (by omega : j.val ≤ m)]
    exact hm
  have hi : Function.Injective (fun i : Fin (m+1) => (g^i.val) x) :=
    fun i j he => (lt_trichotomy i j).elim (fun h => False.elim (no _ _ h he))
      (fun h => h.elim id fun h => False.elim (no _ _ h he.symm))
  exact ⟨m,by simpa using Fintype.card_le_of_injective _ hi,hm⟩

variable (p : ℕ) [Fact p.Prime]

/-- Auxiliary. -/
def covers (g : Factor p) :=
  ∀ x y : Point p, ∃ t : Fin (p+1), (pointAction p g ^ t.val) x = y

/-- Auxiliary. -/
def rotor : Factor p :=
  ((List.ofFn (Listing.factor p).get).find? fun g => decide (covers p g)).getD 1

/-- Paper: `lem:program-queries`.

[Final Version, Fixed queries, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem rotor_spec : covers p (rotor p) := by
  obtain ⟨g,hg⟩ := rotation p
  have hc : covers p g := by
    intro x y
    obtain ⟨t,ht⟩ := hg x y
    obtain ⟨u,hu,he⟩ := first_visit (pointAction p g) x y ⟨t,by rw [← map_pow]; exact ht⟩
    rw [← Nat.card_eq_fintype_card,point_count] at hu
    exact ⟨⟨u,hu⟩,he⟩
  unfold rotor
  cases h : (List.ofFn (Listing.factor p).get).find? (fun g => decide (covers p g)) with
  | none => exact False.elim (List.find?_eq_none.mp h g
      (List.mem_ofFn.mpr ((Listing.factor p).get.surjective g)) (decide_eq_true hc))
  | some a => exact of_decide_eq_true (List.find?_some (p := fun g => decide (covers p g)) h)

variable {r : ℕ} (L : IndexGroup r)

/-- Auxiliary. -/
def rotations : Fin 3 → L.H :=
  ![(rotor L.a,1,1),(1,rotor L.b,1),(1,1,rotor L.c)]

/-- Auxiliary. -/
def firstPoint (q : ℕ) [Fact q.Prime] : Point q := Listing.project q 0

/-- Auxiliary. -/
def starts : Fin 3 → L.Bit :=
  ![.inl (firstPoint L.a),.inr (.inl (firstPoint L.b)),.inr (.inr (firstPoint L.c))]

/-- Paper: `lem:program-queries`.

[Final Version, Fixed queries, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem aligned (i : L.Bit) :
    ∃ (b : Fin 3) (t : ℕ), t < r ∧ L.perm ((rotations L b)^t) (starts L b) = i := by
  have hs := L.size
  rcases i with i|i|i
  · obtain ⟨t,ht⟩ := rotor_spec L.a (firstPoint _) i
    refine ⟨0,t.val,by omega,?_⟩
    rw [← map_pow] at ht
    simpa [rotations,starts,IndexGroup.perm,pointAction] using
      congrArg (Sum.inl (β := Point L.b ⊕ Point L.c)) ht
  · obtain ⟨t,ht⟩ := rotor_spec L.b (firstPoint _) i
    refine ⟨1,t.val,by omega,?_⟩
    rw [← map_pow] at ht
    simpa [rotations,starts,IndexGroup.perm,pointAction] using
      congrArg (fun y => (Sum.inr (Sum.inl y) : L.Bit)) ht
  · obtain ⟨t,ht⟩ := rotor_spec L.c (firstPoint _) i
    refine ⟨2,t.val,by omega,?_⟩
    rw [← map_pow] at ht
    simpa [rotations,starts,IndexGroup.perm,pointAction] using
      congrArg (fun y => (Sum.inr (Sum.inr y) : L.Bit)) ht

variable (ρ : H →* Equiv.Perm I)

/-- Paper: `lem:program-queries`.

[Final Version, Fixed queries, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem conjugate (h : H) (e : Bits I) :
    pureH ρ h * translateBy ρ e * pureH ρ h⁻¹ = translateBy ρ (shift ρ h e) := by
  apply (coords ρ).injective
  simp [coords,pureH,translateBy]
  rfl

/-- Paper: `lem:program-queries`.

[Final Version, Fixed queries, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem shift_bit [DecidableEq I] (h : H) (i : I) :
    shift ρ h (Pi.single i 1) = Pi.single (ρ h i) 1 := by
  funext j
  simp [shift,Pi.single_apply,Equiv.symm_apply_eq]

/-- Paper: `lem:program-queries`.

[Final Version, Fixed queries, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem rotate_sign [Fintype I] (K : Type) [Field K] (h : H) (e : Bits I) (k : Gamma ρ) :
    walsh K e (coords ρ (k * pureH ρ h)).1 = walsh K (shift ρ h e) (coords ρ k).1 := by
  rw [right_move]
  simp [pureH,walsh_shift ρ]

end
end PcpForPpad.Outer.Program
