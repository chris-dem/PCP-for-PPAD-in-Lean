import PcpForPpadFormalizationAndCleanup.Outer.Codes.Interface

namespace PcpForPpad.Outer.Evolution
open Walk
noncomputable section

variable {V D G U K C : Type} [Group G] [Field K] [Fintype G] [Fintype C]
  [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D] [Nonempty V] [Nonempty D]
  (P : Walk V D) {u l : ℝ} {a m : ℕ}
  (g : V × D → G) (T : Bool → V × D → (U → K) ≃ₗ[K] (U → K))
  (ht : ∀ i j, Function.Commute (T true i) (T false j))
  (par : Tag a ↪ D) (x : Variables a D → K)
  (e : Alphabet (V × D) U C K ≃ Fin m) (pad : ℕ)

local notation "E" => (V × D)
local notation "S" => cayleySquare g T (localChecks P x) ht
local notation "J" => (information (V := V) par)
local notation "bad" => wireReject e pad (leftCayley g) S J

/-- Completeness and preprocessing of the full-slot and repeated-control
components on the same set of centers.
Paper: `lem:valid-testing`.

[Final Version, Validity testing, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem preprocess (h : Guarantees P u l g T ht par x) (hl : 0 ≤ l) (hu : l < 1) :
    ∃ laws : (encoder g T P par x).OuterCodeLaws,
    let encode := packedEncode g T P par x laws
    let d := Fintype.card E
    let c := agreementConstant (Fintype.card D) (delta u)
    (∀ y b, bad (send e pad (encode y) b) = ∅) ∧
    ∀ z, let θ := density (bad z)
         θ ≤ threshold d c (delta u) l →
      ∃ y b, density {k | z k ≠ send e pad (encode y) b k} ≤
        (editFactor d + (1+1/(1-l))) * θ := by
  obtain ⟨laws,_,hc,hp,_,hw,_⟩ := h
  refine ⟨laws,fun y b => wire_complete _ _ _ _ _ _ (hc y) b,?_⟩
  intro z θ hz
  have he : density ((S).jointReject J (receivedGrid e pad z)) ≤ θ :=
    density_mono fun _ h => .inl (.inl h)
  obtain ⟨y,hy⟩ := hp (receivedGrid e pad z) (he.trans hz)
  obtain ⟨b,hb⟩ := wire_sound e pad (leftCayley g) S J hw hl hu z
    (packedEncode g T P par x laws y)
  refine ⟨y,b,hb.trans ?_⟩
  conv_rhs => rw [add_mul]
  exact add_le_add_left (hy.trans (mul_le_mul_of_nonneg_left he
    (by unfold editFactor; positivity))) _

end
end PcpForPpad.Outer.Evolution
