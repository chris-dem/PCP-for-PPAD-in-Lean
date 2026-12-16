import PcpForPpadFormalizationAndCleanup.Outer.Programs.Lines

namespace PcpForPpad.Outer.Program
open Walk Finset
noncomputable section

variable {V D U K G : Type} [Field K] [Group G] {c : ℕ}
  (a : Bool) (g : V × D → G) (T : Bool → V × D → (U → K) ≃ₗ[K] (U → K))

local notation "E" => (V × D)

/-- Auxiliary. -/
def moves {E' : Type} (a : Bool) (g : E' → G) := if a then leftCayley g else cayley g

/-- Auxiliary. -/
def readLine (j : E) (z : Grid G E U K) : Line G E U K :=
  fun b i k => if a then z (if b then 0 else 2,k) i j else z (if b then 0 else 1,k) j i

variable [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
  (P : Walk V D) (par : Tag c ↪ D) (x : Variables c D → K)

/-- Auxiliary. -/
def Shared (z : Line G E U K) (f : G → U → K) :=
  Certifies (moves a g) (T a) (localChecks P x a) (information par) z f

/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem shared_check {z : Line G E U K} {f : G → U → K}
    (h : Shared a g T P par x z f) :
    (system a (origin P) (transportEntry a g T) par x).Fits (fun _ => f)
      (z true ∘ position par) := by
  refine ⟨(check_local par P x _ a _).mpr ?_,fun i => h.2.2 _ ⟨i,rfl⟩⟩
  intro b k
  suffices (fun i : E => transportEntry a g T b i.2 i.1 (z true i) k) =
      fun i => z b i k by rw [this]; exact h.1 b k
  funext i
  cases b
  · have he := h.2.1 i ((moves a g i).symm k)
    rw [Equiv.apply_symm_apply] at he
    cases a <;> exact he.symm
  · rfl

variable (laws : (encoder g T P par x).OuterCodeLaws)

include laws in
/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem shared_unique {z w : Line G E U K} {f : G → U → K}
    (hz : Shared a g T P par x z f) (hw : Shared a g T P par x w f) : z = w := by
  have hp : Function.Bijective (system a (origin P) (transportEntry a g T) par x).parity := by
    cases a
    · exact laws.2.1
    · exact laws.1
  have he := System.unique _ hp (shared_check _ _ _ _ _ _ hz) (shared_check _ _ _ _ _ _ hw)
  have ht (i : E) : z true i = w true i := by
    obtain ⟨j,rfl⟩ := (position par).surjective i
    exact congrFun he j
  funext b i k
  cases b
  · obtain ⟨l,rfl⟩ := (moves a g i).surjective k
    rw [hz.2.1,hw.2.1,ht]
  exact congrFun (ht i) k

variable (ht : ∀ i j, Function.Commute (T true i) (T false j))

include ht in
/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem encoded_line (f : G → U → K) (j : Info (V := V) par) :
    Shared a g T P par x (readLine a (position par (.inl j))
      (packedEncode g T P par x laws f)) f := by
  obtain ⟨ha,hb⟩ := Square.directions _ (packed_valid g T ht P par x laws f)
  let d := position par (.inl j)
  refine ⟨?_,?_,?_⟩
  · intro b k
    cases a
    · cases b
      · exact (hb (1,k)).1 d
      · exact (hb (0,k)).1 d
    · cases b
      · exact (ha (2,k)).1 d
      · exact (ha (0,k)).1 d
  · intro i k
    cases a
    · have h := (congrFun ((hb (1,k*g i)).2 i) d)
      change _ = T false i (packedEncode g T P par x laws f (0,k*g i*(g i)⁻¹) d i) at h
      rw [mul_inv_cancel_right] at h
      exact h
    · have h := (congrFun ((ha (2,g i*k)).2 i) d)
      change _ = T true i (packedEncode g T P par x laws f (0,(g i)⁻¹*(g i*k)) i d) at h
      rw [inv_mul_cancel_left] at h
      exact h
  · rintro _ ⟨i,rfl⟩
    funext k
    cases a
    · exact systematic_value _ _ _ _ _ _ _ j i k
    · exact systematic_value _ _ _ _ _ _ _ i j k

include ht in
/-- Compare all entries of a shared systematic line at each center.
The same result covers the row test and the column test.
Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem full_operation [Fintype G] [Nonempty V] [Nonempty D]
    {l δ : ℝ} (hp : (cayley g).Contracts l) (hl : 0 ≤ l)
    (hd : ∀ b, Separated (localChecks P x a b).valid δ)
    (z : Line G E U K) (f y : G → U → K) (hz : Shared a g T P par x z f)
    (j : Info (V := V) par) :
    let w := readLine a (position par (.inl j)) (packedEncode g T P par x laws y)
    (f = y ∧ failed z w = ∅) ∨ (f ≠ y ∧ (δ-l)/4 ≤ density (failed z w)) := by
  intro w
  have hw := encoded_line a g T P par x laws ht y j
  by_cases he : f = y
  · subst f
    have eq : z = w := shared_unique a g T P par x laws hz hw
    exact Or.inl ⟨rfl,by rw [eq]; simp [failed]⟩
  have hm : (moves a g).Contracts l := by
    cases a
    · exact hp
    · exact left_contracts hp
  exact Or.inr ⟨he,Certifies.gap hz hw hm hl hd ⟨_,j,rfl⟩ he⟩

end
end PcpForPpad.Outer.Program
