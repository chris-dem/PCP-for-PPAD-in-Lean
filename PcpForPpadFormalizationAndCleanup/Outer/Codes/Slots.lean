import PcpForPpadFormalizationAndCleanup.Outer.Codes.Assembly

namespace PcpForPpad.Outer
open Finset
noncomputable section

/-- Auxiliary. -/
def Entry (H : Type) : Slot → Type
  | none => Unit
  | some _ => H × H

variable {H I V D W : Type} [Group H] [Fintype H] [Fintype I]
  (ρ : H →* Equiv.Perm I) (K : Type) [Field K]

/-- Auxiliary. -/
instance entryFintype (H : Type) [Fintype H] (s : Slot) : Fintype (Entry H s) := by
  cases s
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype (H × H))

/-- Auxiliary. -/
def matrixView (H : Type) : (H × H → K) ≃ₗ[K] Matrix H H K where
  toFun x := Matrix.of fun i j => x (i,j)
  invFun x i := x i.1 i.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [DecidableEq H] (e : Fin 3 → Bits I) (a : V × D → Gamma ρ)

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
def slotMap (b : Bool) (i : V × D) : (s : Slot) →
    (Entry H s → K) ≃ₗ[K] (Entry H s → K)
  | none => LinearEquiv.refl _ _
  | some (r,l,h) =>
    let M := matrixView K H
    (M.trans (if b then leftTwist ρ K (e r) l (a i)
      else rightTwist ρ K (e r) h (a i))).trans M.symm

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem slot_commute (s : Slot) (i j : V × D) :
    Function.Commute (slotMap ρ K e a true i s) (slotMap ρ K e a false j s) := by
  rintro f
  rcases s with _ | ⟨r,l,h⟩
  · rfl
  · exact congrArg (matrixView K H).symm (twist_commute ρ K (e r) l h (a i) (a j)
      (matrixView K H f))

/-- Auxiliary. -/
abbrev Bundle (H : Type) (w : W → Slot) := Σ i, Entry H (w i)

variable (w : W → Slot)

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
def bundleMap (b : Bool) (i : V × D) : (Bundle H w → K) ≃ₗ[K] (Bundle H w → K) where
  toFun f j := slotMap ρ K e a b i (w j.1) (fun u => f ⟨j.1,u⟩) j.2
  invFun f j := (slotMap ρ K e a b i (w j.1)).symm (fun u => f ⟨j.1,u⟩) j.2
  left_inv f := funext fun j => congrFun (LinearEquiv.symm_apply_apply
    (slotMap ρ K e a b i (w j.1)) (fun u => f ⟨j.1,u⟩)) j.2
  right_inv f := funext fun j => congrFun (LinearEquiv.apply_symm_apply
    (slotMap ρ K e a b i (w j.1)) (fun u => f ⟨j.1,u⟩)) j.2
  map_add' f g := funext fun j => congrFun (map_add (slotMap ρ K e a b i (w j.1))
    (fun u => f ⟨j.1,u⟩) (fun u => g ⟨j.1,u⟩)) j.2
  map_smul' t f := funext fun j => congrFun (map_smul (slotMap ρ K e a b i (w j.1))
    t (fun u => f ⟨j.1,u⟩)) j.2

/-- Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem bundle_commute (i j : V × D) :
    Function.Commute (bundleMap ρ K e a w true i) (bundleMap ρ K e a w false j) :=
  fun f => funext fun z => congrFun (slot_commute ρ K e a (w z.1) i j (fun u => f ⟨z.1,u⟩)) z.2

variable {c : ℕ} [Fintype V] [DecidableEq V] (P : Walk V D) (par : Tag c ↪ D)
  (x : Variables c D → K)

/-- Auxiliary. -/
def slotTransport (b : Bool) (s : Slot) :=
  transportEntry b a (fun d i => slotMap ρ K e a d i s)

/-- Auxiliary. -/
def allSlots := ∀ b s, Function.Bijective
  (system b (origin P) (slotTransport ρ K e a b s) par x).parity

lemma component (b : Bool) (i : W) (f : Tag c × V → Gamma ρ → Bundle H w → K)
    (p : Tag c × V) (k : Gamma ρ) (u : Entry H (w i)) :
    (system b (origin P) (transportEntry b a (bundleMap ρ K e a w)) par x).parity f p k ⟨i,u⟩ =
      (system b (origin P) (slotTransport ρ K e a b (w i)) par x).parity
        (fun j y t => f j y ⟨i,t⟩) p k u := by
  simp only [System.parity,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  simp only [system,slotTransport]
  split_ifs
  · simp only [LinearMap.smul_apply,Pi.smul_apply,LinearEquiv.coe_toLinearMap,transportEntry]
    split <;> rfl
  · rfl

/-- Repeated and heterogeneous slots need no new determinant factors.
Paper: `lem:outer-twists`.

[Final Version, Signed transports, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem bundle_laws [Fintype W] [DecidableEq I] (h : allSlots ρ K e a P par x) :
    (encoder a (bundleMap ρ K e a w) P par x).OuterCodeLaws := by
  have inv (b : Bool) : Function.Bijective
      (system b (origin P) (transportEntry b a (bundleMap ρ K e a w)) par x).parity := by
    suffices hi : Function.Injective
        (system b (origin P) (transportEntry b a (bundleMap ρ K e a w)) par x).parity from
      ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
    intro f g he
    funext p k ⟨i,u⟩
    have eq := (h b (w i)).1 (a₁ := fun j y t => f j y ⟨i,t⟩)
      (a₂ := fun j y t => g j y ⟨i,t⟩) (by
        funext q y v
        rw [← component ρ K e a w P par x b i f,← component ρ K e a w P par x b i g,he])
    exact congrFun (congrFun (congrFun eq p) k) u
  exact ⟨inv true,inv false,compatibility _ _ _ _ _ (bundle_commute ρ K e a w)⟩

end
end PcpForPpad.Outer
