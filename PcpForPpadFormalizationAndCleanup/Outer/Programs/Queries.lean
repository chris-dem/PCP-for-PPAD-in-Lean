import PcpForPpadFormalizationAndCleanup.Expanders.Sampling
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Generators

namespace PcpForPpad.Outer.Program
open Walk Finset
noncomputable section

/-- Identity, the two axis directions and their reverses, both sides of
the small-group walk, and the three blocks' flip and rotation labels.
Paper: `lem:program-queries`.

[Final Version, Fixed queries, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
abbrev Port (D B : Type) := Option ((Bool × Bool × D) ⊕ (Bool × Bool × B) ⊕ (Fin 3 × Fin 3))

variable {G D B I H : Type} [Group H] (ρ : H →* Equiv.Perm I)

/-- Auxiliary. -/
def sided {G : Type} [Group G] (left rev : Bool) (a : G) : Equiv.Perm G :=
  let b := if rev then a⁻¹ else a
  if left then Equiv.mulLeft b else Equiv.mulRight b

/-- Auxiliary. -/
def pureH (b : H) : Gamma ρ := ⟨1,b⟩

/-- Auxiliary. -/
def translateBy (x : Bits I) : Gamma ρ := ⟨Multiplicative.ofAdd x,1⟩

/-- Paper: `lem:program-queries`.

[Final Version, Fixed queries, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
def queries (a : D → Gamma ρ) (h : B → H) (flip : Fin 3 → Bits I)
    (rot : Fin 3 → H) : Walk (Gamma ρ) (Port D B)
  | none => Equiv.refl _
  | some (.inl (l,v,i)) => sided l v (a i)
  | some (.inr (.inl (l,v,i))) => sided l v (pureH ρ (h i))
  | some (.inr (.inr (i,j))) => Equiv.mulRight
    (![translateBy ρ (flip i),pureH ρ (rot i),pureH ρ (rot i)⁻¹] j)

/-- Paper: `lem:program-queries`.

[Final Version, Fixed queries, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem query_count [Fintype D] [Fintype B] :
    Fintype.card (Port D B) = 4*Fintype.card D + 4*Fintype.card B + 10 := by
  simp [Port]
  omega

variable {Q X Y : Type} (P : Walk G Q)

/-- Auxiliary. -/
def view (x : G → X) (k : G) (q : Q) := x (P q k)

/-- Auxiliary. -/
def touched (S : Set G) : Set G := {k | ∃ q, P q k ∈ S}

/-- Paper: `lem:program-queries`.

[Final Version, Fixed queries, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem touched_bound [Fintype G] [Fintype Q] (S : Set G) :
    density (touched P S) ≤ Fintype.card Q * density S := by
  have he (q : Q) : density {k | P q k ∈ S} = density S := by
    unfold density
    apply Fintype.expect_equiv (P q)
    intro k
    simp [hit,Set.indicator]
  apply (union_bound (fun q => {k | P q k ∈ S})).trans
  simp [he]

/-- Every check sees the entire tuple through these same ports.
Paper: `lem:program-queries`.

[Final Version, Fixed queries, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
def rejects (test : G → (Q → X) → Prop) (x : G → X) :=
  {k | test k (view P x k)}

variable [Fintype G] [Fintype Q]

/-- Paper: `lem:program-queries`.

[Final Version, Fixed queries, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem change_bound (test : G → (Q → X) → Prop) (x y : G → X) :
    density (rejects P test y) ≤ density (rejects P test x) +
      Fintype.card Q * density {k | x k ≠ y k} := by
  apply le_trans _ (add_le_add_right (touched_bound P {k | x k ≠ y k}) (density (rejects P test x)))
  apply le_trans _ (density_union _ _)
  apply density_mono
  intro k hk
  by_cases h : view P x k = view P y k
  · exact Or.inl (show test k (view P x k) by rw [h]; exact hk)
  exact Or.inr (Function.ne_iff.mp h)

/-- Paper: `lem:program-queries`.

[Final Version, Fixed queries, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem perfect_bound (test : G → (Q → X) → Prop) (x y : G → X)
    (hx : ∀ k, ¬test k (view P x k)) :
    density (rejects P test y) ≤ Fintype.card Q * density {k | x k ≠ y k} := by
  have e : rejects P test x = ∅ := Set.eq_empty_of_forall_notMem hx
  simpa [e,density,hit] using change_bound P test x y

end
end PcpForPpad.Outer.Program
