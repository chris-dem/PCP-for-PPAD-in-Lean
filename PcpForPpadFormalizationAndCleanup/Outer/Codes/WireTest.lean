import PcpForPpadFormalizationAndCleanup.Outer.Codes.Descriptions

namespace PcpForPpad.Outer
open Walk Finset
open scoped BigOperators
noncomputable section

/-- Auxiliary. -/
abbrev Alphabet (D U C K : Type) := (Part → D → D × U → K) × (C → Bool)

variable {D G U C K : Type} {n : ℕ} [Field K]
  (e : Alphabet D U C K ≃ Fin n) (pad : ℕ)

/-- Auxiliary. -/
def send (z : Grid G D U K) (c : C → Bool) (k : G) := wire e pad (rowsOf z k,c)

/-- Auxiliary. -/
def receive (x : G → List Bool) (k : G) := parse (unpack e pad (x k))

/-- Auxiliary. -/
def receivedGrid (x : G → List Bool) : Grid G D U K :=
  fun v i j u => (receive e pad x v.2).1 v.1 i (j,u)

variable [Fintype D] (P : Walk G D) (S : Square G D U K) (J : Set D)

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
def wireReject (x : G → List Bool) :=
  S.jointReject J (receivedGrid e pad x) ∪
    {k | unpack e pad (x k) = none} ∪
    {k | ∃ i, (receive e pad x k).2 ≠ (receive e pad x (P i k)).2}

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem wire_complete (z : Grid G D U K) (h : S.jointReject J z = ∅) (c : C → Bool) :
    wireReject e pad P S J (send e pad z c) = ∅ := by
  have he (k : G) : unpack e pad (send e pad z c k) = some (rowsOf z k,c) :=
    (unpack_iff ..).mpr rfl
  have hz : receivedGrid e pad (send e pad z c) = z := by
    funext ⟨s,k⟩ i j u
    simp [receivedGrid,receive,he,parse,rowsOf]
  simp [wireReject,hz,h,receive,he,parse]

variable [Fintype G] [Nonempty G] [Nonempty D] [Fintype C] {l : ℝ}

/-- The outer test reads the same data and control at every repeated
address. The edit charge includes the centres with noncanonical padding.
Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem wire_sound (hp : P.Contracts l) (hl : 0 ≤ l) (hu : l < 1)
    (x : G → List Bool) (z : Grid G D U K) :
    ∃ c : C → Bool, density {k | x k ≠ send e pad z c k} ≤
      Square.dist (receivedGrid e pad x) z +
      (1+1/(1-l))*density (wireReject e pad P S J x) := by
  classical
  let f := fun k => (receive e pad x k).2
  let R := wireReject e pad P S J x
  let M := {k | ∃ s, receivedGrid e pad x (s,k) ≠ z (s,k)}
  have hm : (𝔼 k, density {i | f k ≠ f (P i k)}) ≤ density R := by
    apply expect_le_expect
    intro k _
    apply expect_le univ_nonempty
    intro i _
    by_cases hi : f k = f (P i k)
    · simpa [hit,hi] using hit_nonneg R k
    · have h : k ∈ R := .inr ⟨i,hi⟩
      simp [hit,h,hi]
  obtain ⟨c,hc⟩ := repeated_control hp hl hu f
  have hc' := hc.trans (div_le_div_of_nonneg_right hm (by linarith : 0 ≤ 1-l))
  have sub : {k | x k ≠ send e pad z c k} ⊆ M ∪ (R ∪ {k | f k ≠ c}) := by
    intro k hk
    by_cases h : k ∈ M
    · exact Or.inl h
    right
    by_cases hr : k ∈ R
    · exact Or.inl hr
    right
    intro he
    have hu' : unpack e pad (x k) ≠ none := fun h' => hr (.inl (.inr h'))
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hu'
    have hrec : receive e pad x k = a := by unfold receive; rw [ha]; rfl
    have heq : a = (rowsOf z k,c) := by
      rw [← hrec]
      refine Prod.ext ?_ he
      funext s i ⟨j,u⟩
      have hh : receivedGrid e pad x (s,k) = z (s,k) :=
        Classical.byContradiction fun hh => h ⟨s,hh⟩
      exact congrFun (congrFun (congrFun hh i) j) u
    rw [heq] at ha
    exact hk ((unpack_iff ..).mp ha).symm
  refine ⟨c,(density_mono sub).trans ((density_union _ _).trans ?_)⟩
  have he := density_union R {k | f k ≠ c}
  change _ ≤ density M + (1+1/(1-l))*density R
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith

end
end PcpForPpad.Outer
