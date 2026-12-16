import PcpForPpadFormalizationAndCleanup.Outer.Representation.Raw
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Interface

namespace PcpForPpad.Outer.Evolution
open Walk Finset
noncomputable section

variable {V D G U K : Type} [Group G] [Field K] [DecidableEq G] [DecidableEq U]
  {k c s m n a : ℕ} (loc : Fin k ↪ G × U)

/-- Auxiliary. -/
def put (K : Type) [Field K] (v : Word (k+c)) (g : G) (u : U) : K :=
  ∑ i, if loc i = (g,u) ∧ v (Fin.castAdd c i) then 1 else 0

omit [Group G] in
/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem placed (v : Word (k+c)) (j : Fin k) :
    put loc K v (loc j).1 (loc j).2 = if v (Fin.castAdd c j) then 1 else 0 := by
  unfold put
  rw [sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

local notation "E" => (V × D)
variable [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
  (g : V × D → G) (T : Bool → V × D → (U → K) ≃ₗ[K] (U → K))
  (P : Walk V D) (par : Tag a ↪ D) (x : Variables a D → K)
  (i : Info (V := V) par)
  (sites : G ≃ Fin (s+1)) (labels : Fin n ≃ (V × D))
  (letters : ((Part → (V × D) → (V × D) × U → K) × Word c) ≃ Fin m)

/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
def fromSquare (laws : (encoder g T P par x).OuterCodeLaws) :
    Raw G E (E × U) K k c s m n where
  sites := sites
  letters := letters
  rows v := rowsOf (packedEncode g T P par x laws (put loc K v))
  address j := ((loc j).1,position par (.inl i),position par (.inl i),(loc j).2)
  moves := leftCayley g
  twist := rowTwist (T true)
  checks := localChecks P x true
  labels := labels

/-- All four parts are stored. Decoding uses one systematic cell at each
of the assigned addresses and reads the corrected repeated clock.
Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem square_laws [Fintype G] [Nonempty V] [Nonempty D] {l u : ℝ}
    (ht : ∀ i j, Function.Commute (T true i) (T false j))
    (h : Guarantees P u l g T ht par x)
    (hl : 0 ≤ l) (hb : l ≤ delta u/16) (hp : 0 < delta u) (hu : delta u ≤ 1) :
    ∃ laws : (encoder g T P par x).OuterCodeLaws,
      (fromSquare loc g T P par x i sites labels letters laws).Laws l (delta u) := by
  obtain ⟨laws,_,_,_,hd,hc,he⟩ := h
  refine ⟨laws,?_,fun v => he _,hc,hd,hl,hb,hp,hu⟩
  intro v j
  simp only [fromSquare,rowsOf,systematic_value,placed]

end
end PcpForPpad.Outer.Evolution
