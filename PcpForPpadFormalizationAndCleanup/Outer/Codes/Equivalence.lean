import PcpForPpadFormalizationAndCleanup.Outer.Codes.Faces

namespace PcpForPpad.Outer
open Walk Finset
noncomputable section

variable {V D U K G : Type} [Field K] [Group G] {c : ℕ}
  (g : V × D → G) (T : Bool → V × D → (U → K) ≃ₗ[K] (U → K))
  (ht : ∀ i j, Function.Commute (T true i) (T false j))
  [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
  (P : Walk V D) (par : Tag c ↪ D) (x : Variables c D → K)

local notation "E" => (V × D)
local notation "Y" => (G → U → K)
local notation "S" => (cayleySquare g T (localChecks P x) ht)
local notation "A" => (encoder g T P par x)

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem exact_full (z : Grid G E U K) (hz : (S).Exact z) :
    (A).Full (splitFace par (face z)) := by
  apply (full_iff ..).mpr
  obtain ⟨ha,hb⟩ := Square.directions _ hz
  have eq := reconstruct g T _ ht z hz
  have loc (v : Part × G) : (S).checks.valid v (draw g T (face z) v) := by
    rw [eq]
    exact Classical.byContradiction fun h => hz v (.inl h)
  constructor
  · intro i b k
    cases b
    · exact (loc (1,k)).1 i
    · exact (loc (0,k)).1 i
  · intro j b k
    cases b
    · exact (loc (2,k)).2 j
    · exact (loc (0,k)).2 j

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem full_exact (w : E → E → Y) (hw : (A).Full (splitFace par w)) :
    (S).Exact (draw g T w) := by
  have h := (full_iff ..).mp hw
  rintro ⟨s,k⟩ (hn|⟨i,hi⟩)
  · apply hn
    constructor
    · intro i
      exact valid_map _ (layerMap g T true (low true s) i) _ (h.1 i (low false s)) k
    · intro j
      simp_rw [draw_other g T ht]
      exact valid_map _ (layerMap g T false (low false s) j) _ (h.2 j (low true s)) k
  · have e := draw_edges g T (localChecks P x) ht w (s,k)
    cases i with
    | inl i => exact hi (e.1 i)
    | inr j => exact hi (e.2 j)

/-- Auxiliary. -/
def joinFace (y : Pos (V := V) par → Pos (V := V) par → Y) :=
  fun i j => y ((position par).symm i) ((position par).symm j)

/-- Auxiliary. -/
def information : Set E := Set.range fun i : Info (V := V) par => position par (.inl i)

variable (laws : (encoder g T P par x).OuterCodeLaws)

/-- The packed encoder at all four parts with the matching edges restored.
Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
def packedEncode (laws : (A).OuterCodeLaws) : Y →ₗ[K] Grid G E U K where
  toFun y := draw g T (joinFace par ((A).encode laws y))
  map_add' y z := by
    funext v i j
    simp [draw,joinFace,map_add]
  map_smul' t y := by
    funext v i j
    simp [draw,joinFace]

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem packed_valid (y : Y) : (S).Exact (packedEncode g T P par x laws y) := by
  apply full_exact
  have he : splitFace par (joinFace par ((A).encode laws y)) = (A).encode laws y := by
    funext i j; simp [splitFace,joinFace]
  rw [he]
  exact (A).full laws (fun _ _ => y)

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem systematic_value (y : Y) (i j : Info (V := V) par) (k : G) :
    packedEncode g T P par x laws y (0,k) (position par (.inl i)) (position par (.inl j)) =
      y k := by
  change (A).encode laws y ((position par).symm (position par (.inl i)))
    ((position par).symm (position par (.inl j))) k = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem packed_injective [Nonempty (Info (V := V) par)] :
    Function.Injective (packedEncode g T P par x laws) := by
  obtain ⟨i⟩ := ‹Nonempty (Info (V := V) par)›
  intro y z h
  funext k
  rw [← systematic_value g T P par x laws y i i,← systematic_value g T P par x laws z i i,h]

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem accepted_encoding [Nonempty (Info (V := V) par)] (z : Grid G E U K)
    (hz : (S).Exact z) (hc : (S).duplicateErrors (information par) z = ∅) :
    ∃ y, packedEncode g T P par x laws y = z := by
  obtain ⟨i⟩ := ‹Nonempty (Info (V := V) par)›
  let a := position par (.inl i)
  let y := face z a a
  have hf := exact_full g T ht P par x z hz
  have he : splitFace par (face z) = (A).encode laws y := by
    apply (OuterCode.duplicated _ _ _ hf _).mpr
    intro b d
    funext k
    exact Square.rectangle _ _ hc _ _ a a ⟨b,rfl⟩ ⟨d,rfl⟩ ⟨i,rfl⟩ ⟨i,rfl⟩ k
  refine ⟨y,?_⟩
  change draw g T (joinFace par ((A).encode laws y)) = z
  rw [← he]
  have hid : joinFace par (splitFace par (face z)) = face z := by
    funext b d; simp [joinFace,splitFace]
  rw [hid]
  exact reconstruct g T _ ht _ hz

end
end PcpForPpad.Outer
