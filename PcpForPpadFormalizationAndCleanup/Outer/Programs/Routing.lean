import PcpForPpadFormalizationAndCleanup.Macrograph.Local

namespace PcpForPpad.Outer.Program
open Macro

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem complete {A : Type} [Finite A] (R : A → A → Prop)
    (fn : ∀ i j k, R i j → R i k → j = k) (inj : ∀ i j k, R i k → R j k → i = j) :
    ∃ π : Equiv.Perm A, ∀ i j, R i j → π i = j := by
  classical
  let S := {i | ∃ j, R i j}
  let T := {j | ∃ i, R i j}
  have hs (i : S) : ∃ j : T, R i.val j.val := by
    obtain ⟨j,hj⟩ := i.property
    exact ⟨⟨j,i,hj⟩,hj⟩
  choose f hf using hs
  have hb : Function.Bijective f := by
    constructor
    · intro i j he
      have hi := hf i
      rw [he] at hi
      exact Subtype.ext (inj _ _ _ hi (hf j))
    · intro j
      obtain ⟨i,hi⟩ := j.property
      exact ⟨⟨i,j,hi⟩,Subtype.ext (fn _ _ _ (hf _) hi)⟩
  let e := Equiv.ofBijective f hb
  refine ⟨e.extendSubtype,fun i j hij => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e i ⟨j,hij⟩]
  exact fn _ _ _ (hf _) hij

variable {n : ℕ} (I : EOLCircuitInstance n) (p : Phase)
local notation "Row" => Fin (height I)

/-- Auxiliary. -/
abbrev Colour := Bool × Bool × Bool

/-- Separate channels for each argument and source tape.
Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem operands (t tape : Bool) (c : Colour) :
    ∃ π : Equiv.Perm Row, ∀ i : Row, ∀ j, channel I p i = c →
      (record I p i).arg t = some (tape,j) → (π i).val = j := by
  let R (i j : Row) := channel I p i = c ∧ (record I p i).arg t = some (tape,j.val)
  have fn : ∀ i j k, R i j → R i k → j = k := by
    intro i j k h h'
    exact Fin.ext (congrArg Prod.snd (Option.some.inj (h.2.symm.trans h'.2)))
  have inj : ∀ i j k, R i k → R j k → i = j := by
    intro i j k h h'
    exact Fin.ext ((multiplicity I p).1 h.2 h'.2 (h.1.trans h'.1.symm))
  obtain ⟨π,hπ⟩ := complete R fn inj
  refine ⟨π,fun i j hc hj => ?_⟩
  have hb : j < height I := (record_fits I p i.isLt).2.1 t _ hj
  exact congrArg Fin.val (hπ i ⟨j,hb⟩ ⟨hc,hj⟩)

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem comparisons (tape : Bool) :
    ∃ π : Equiv.Perm Row, ∀ i : Row, ∀ j,
      (record I p i).cmp = some (tape,j) → (π i).val = j := by
  let R (i j : Row) := (record I p i).cmp = some (tape,j.val)
  have fn : ∀ i j k, R i j → R i k → j = k := by
    intro i j k h h'
    exact Fin.ext (congrArg Prod.snd (Option.some.inj (h.symm.trans h')))
  have inj : ∀ i j k, R i k → R j k → i = j := by
    intro i j k h h'
    exact Fin.ext ((multiplicity I p (s := false) (t := false)).2 h h')
  obtain ⟨π,hπ⟩ := complete R fn inj
  refine ⟨π,fun i j hj => ?_⟩
  have hb : j < height I := (record_fits I p i.isLt).2.2 _ hj
  exact congrArg Fin.val (hπ i ⟨j,hb⟩ hj)

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem routed_edit {A K : Type} [DecidableEq A] [AddCommGroup K]
    (π : Equiv.Perm A) (f : A → K) (j : A) (d : K) :
    (f + Pi.single j d) ∘ π = f ∘ π + Pi.single (π.symm j) d := by
  funext k
  simp [Pi.single_apply,Equiv.eq_symm_apply]

end PcpForPpad.Outer.Program
