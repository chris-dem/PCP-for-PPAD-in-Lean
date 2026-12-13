import PcpForPpadFormalizationAndCleanup.Problems

/-!
# The macrograph: computed prefixes and endpoints

Two pieces of the sparse macrograph construction (Section 7 of the paper).

1. **Computed prefixes** (Lemma "Unique prefixes and the first obstruction"). A
   transcript is filled position by position: the bit at position `i` is computed by
   a rule `step i` from earlier bits, and position `i` may carry an extra comparison
   `ok i`. A *valid prefix of length `k`* has positions `< k` filled correctly with
   all comparisons passing, and blanks from `k` on. We prove: valid prefixes are
   unique, equal to the truncated *template* (the run of the rules with comparisons
   ignored), and exist exactly up to the first failed comparison.

2. **Endpoints are solutions.** The two ways a macrograph vertex can lack a
   neighbour translate into `End-of-Line` solutions, using the source promise.
-/

namespace PcpForPpad

section Prefix

variable (step : ℕ → (ℕ → Bool) → Bool) (ok : ℕ → (ℕ → Bool) → Prop)

/-- The template: run every rule, ignoring the comparisons.

Paper: `def:prefixes`, `lem:prefix`.

[Definition 7.1 (Computed prefixes), p. 34](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=34)
[Lemma 7.2 (Unique prefixes and the first obstruction), p. 35](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=35) -/
def template : ℕ → Bool
  | i => step i (fun j => if _h : j < i then template j else false)

/-- Keep positions `< k`, blank the rest.

Auxiliary. -/
def trunc (k : ℕ) (w : ℕ → Bool) : ℕ → Bool := fun j => if j < k then w j else false

/-- A valid prefix of length `k`.

Paper: `def:prefixes`, `lem:prefix`.

[Definition 7.1 (Computed prefixes), p. 34](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=34)
[Lemma 7.2 (Unique prefixes and the first obstruction), p. 35](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=35) -/
def ValidPrefix (k : ℕ) (w : ℕ → Bool) : Prop :=
  (∀ i < k, w i = step i w ∧ ok i w) ∧ ∀ j, k ≤ j → w j = false

variable {step ok}
variable (hstep : ∀ i w w', (∀ j < i, w j = w' j) → step i w = step i w')
variable (hok : ∀ i w w', (∀ j ≤ i, w j = w' j) → (ok i w ↔ ok i w'))
include hstep

lemma template_eq (i : ℕ) : template step i = step i (template step) := by
  rw [template]
  apply hstep
  intro j hj
  simp [hj]

/-- A valid prefix agrees with the template on its occupied positions. -/
lemma ValidPrefix.eq_template {k : ℕ} {w : ℕ → Bool} (hw : ValidPrefix step ok k w) :
    ∀ i < k, w i = template step i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rw [(hw.1 i hi).1, template_eq hstep i]
    apply hstep
    intro j hj
    exact ih j hj (lt_trans hj hi)

/-- **Uniqueness.** The valid prefix of length `k`, if any, is the truncated template.

Paper: `lem:prefix`.

[Lemma 7.2 (Unique prefixes and the first obstruction), p. 35](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=35) -/
theorem ValidPrefix.eq_trunc {k : ℕ} {w : ℕ → Bool} (hw : ValidPrefix step ok k w) :
    w = trunc k (template step) := by
  funext j
  unfold trunc
  split_ifs with hj
  · exact hw.eq_template hstep j hj
  · exact hw.2 j (not_lt.1 hj)

include hok

/-- **Existence up to the first obstruction.** A valid prefix of length `k` exists iff
every comparison at a position `< k` passes on the template.

Paper: `lem:prefix`.

[Lemma 7.2 (Unique prefixes and the first obstruction), p. 35](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=35) -/
theorem exists_validPrefix_iff (k : ℕ) :
    (∃ w, ValidPrefix step ok k w) ↔ ∀ i < k, ok i (template step) := by
  have hagree : ∀ i < k, ∀ j ≤ i, trunc k (template step) j = template step j := by
    intro i hi j hj; simp [trunc, lt_of_le_of_lt hj hi]
  constructor
  · rintro ⟨w, hw⟩ i hi
    have hwe := hw.eq_trunc hstep
    have := (hw.1 i hi).2
    rw [hwe] at this
    exact (hok i _ _ (hagree i hi)).1 this
  · intro h
    refine ⟨trunc k (template step), ?_, ?_⟩
    · intro i hi
      constructor
      · have : trunc k (template step) i = template step i := by simp [trunc, hi]
        rw [this, template_eq hstep i]
        apply hstep
        intro j hj; simp [trunc, lt_trans hj hi]
      · exact (hok i _ _ (hagree i hi)).2 (h i hi)
    · intro j hj; simp [trunc, not_lt.2 hj]

/-- **Valid lengths form an initial interval**, and if `k` is valid but `k + 1` is not,
the comparison at position `k` fails on the template (the *first obstruction*).

Paper: `lem:prefix`.

[Lemma 7.2 (Unique prefixes and the first obstruction), p. 35](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=35) -/
theorem validPrefix_mono {j k : ℕ} (hjk : j ≤ k) (hk : ∃ w, ValidPrefix step ok k w) :
    ∃ w, ValidPrefix step ok j w := by
  rw [exists_validPrefix_iff hstep hok] at hk ⊢
  exact fun i hi => hk i (lt_of_lt_of_le hi hjk)

/-- Paper: `lem:prefix`.

[Lemma 7.2 (Unique prefixes and the first obstruction), p. 35](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=35) -/
theorem first_obstruction {k : ℕ} (hk : ∃ w, ValidPrefix step ok k w)
    (hk1 : ¬ ∃ w, ValidPrefix step ok (k + 1) w) : ¬ ok k (template step) := by
  rw [exists_validPrefix_iff hstep hok] at hk hk1
  intro hok'
  apply hk1
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
  · exact hk i h
  · exact h ▸ hok'

end Prefix

section EndOfLine

namespace EOLInstance

variable {n : ℕ} (I : EOLInstance n)

/-- **Missing successor gives a solution.** In phase 1 the macrograph lacks a
successor when `A = Q_x` is a valid transcript (`P (S x) = x`) and the forward
transcript for `y = S x` fails (`P (S y) ≠ y`). Then `y` is a solution: it is
nonzero by the promise.

Paper: `lem:macrograph`.

[Lemma 7.6 (Macrograph interface; endpoint part), p. 39](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=39) -/
theorem missing_successor_solution (hI : I.Promise) {x : Word n}
    (hx : I.P (I.S x) = x) (hy : I.P (I.S (I.S x)) ≠ I.S x) : I.IsSolution (I.S x) := by
  refine ⟨?_, Or.inl hy⟩
  intro h0
  -- then `x = P (S x) = P 0 = 0`, so `S x = S 0 ≠ 0`
  have : x = 0 := by rw [← hx, h0, hI.1]
  exact hI.2.1 (this ▸ h0)

/-- **Missing predecessor gives a solution unless it is the source.** In phase 2
the macrograph lacks a predecessor when `B = Q_y` and the reconstruction fails
(`S (P y) ≠ y`). If `y ≠ 0` this is a solution.

Paper: `lem:macrograph`.

[Lemma 7.6 (Macrograph interface; endpoint part), p. 39](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=39) -/
theorem missing_predecessor_solution {y : Word n} (hy0 : y ≠ 0)
    (hy : I.S (I.P y) ≠ y) : I.IsSolution y := ⟨hy0, Or.inr hy⟩

/-- **The source is the unique exception.** Under the promise, `y = 0` has a valid
forward transcript but its reconstruction fails, so it produces the distinguished
source of the macrograph.

Paper: `lem:macrograph`.

[Lemma 7.6 (Macrograph interface; endpoint part), p. 39](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=39) -/
theorem source_is_exception (hI : I.Promise) :
    I.P (I.S 0) = 0 ∧ I.S (I.P 0) ≠ 0 := by
  refine ⟨hI.2.2, ?_⟩
  rw [hI.1]; exact hI.2.1

end EOLInstance

end EndOfLine

end PcpForPpad
