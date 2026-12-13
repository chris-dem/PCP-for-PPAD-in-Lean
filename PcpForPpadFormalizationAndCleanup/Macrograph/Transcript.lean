import PcpForPpadFormalizationAndCleanup.Macrograph.Normalization
import PcpForPpadFormalizationAndCleanup.Macrograph

namespace PcpForPpad.Macro
open Cslib.Circuits

/-- Paper: `def:prefixes`.

[Final Version, Computed prefixes, p. 4](../../paper/PCP-for-PPAD-final.pdf#page=4) -/
inductive Direction | forward | reconstruction
  deriving DecidableEq
open Direction

variable {n : ℕ} (I : EOLCircuitInstance n)

/-- Auxiliary. -/
def span := 2 ^ bitBound (3 * (2*n + I.S.size + I.P.size))
/-- Auxiliary. -/
def height := 2 * span I

lemma span_gt : 3 * (2*n + I.S.size + I.P.size) < span I :=
  lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_pow_clog (by decide) _)

lemma height_pos : 0 < height I := by unfold height span; positivity

/-- Paper: `lem:normalize`.

[Final Version, Copy trees, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
theorem height_bound : height I ≤ 12 * I.N := by
  let k := 3 * (2*n + I.S.size + I.P.size)
  have he := Nat.pow_pred_clog_lt_self 2 (show 1 < k+2 by omega)
  have hp := bitBound_pos k
  change 2 ^ (bitBound k - 1) < k+2 at he
  change 2 * 2 ^ bitBound k ≤ _
  rw [← Nat.sub_add_cancel hp, pow_succ, Nat.succ_eq_add_one]
  change 2 * (2 ^ (bitBound k - 1) * 2) ≤ _
  have := I.size_bound
  unfold k at *
  omega

/-- Auxiliary. -/
def first : Direction → CircuitB n n
  | forward => I.S
  | reconstruction => I.P

/-- Auxiliary. -/
def second : Direction → CircuitB n n
  | forward => I.P
  | reconstruction => I.S

variable (d : Direction) (y : Word n)

/-- Auxiliary. -/
def mid := (first I d).eval Boolean.interpretation y
/-- Auxiliary. -/
def last := (second I d).eval Boolean.interpretation (mid I d y)
/-- Auxiliary. -/
def comparison (i : Fin n) := span I + terminal (second I d) i

lemma fits (i : Fin n) : start i < span I ∧ terminal (first I d) i < span I ∧
    comparison I d i < height I := by
  have := span_gt I
  cases d <;> simp only [comparison, height, first, second, start, terminal] <;> omega

/-- Auxiliary. -/
def perm (j : ℕ) :=
  if d = forward then j else if j < span I then span I+j else
    if j < height I then j-span I else j

@[simp] lemma perm_perm (j : ℕ) : perm I d (perm I d j) = j := by
  unfold perm height
  split_ifs <;> omega

@[simp] lemma perm_lt (j : ℕ) : perm I d j < height I ↔ j < height I := by
  unfold perm height
  split_ifs <;> omega

/-- Auxiliary. -/
abbrev Stream := ℕ → Bool

/-- The order is logical. Physical addresses use the involution perm.
Paper: `def:prefixes`.

[Final Version, Computed prefixes, p. 4](../../paper/PCP-for-PPAD-final.pdf#page=4) -/
def run (j : ℕ) : Bool :=
  if j < span I then values (first I d) y j
  else values (second I d) (mid I d y) (j-span I)

/-- Auxiliary. -/
def step (j : ℕ) (w : Stream) : Bool :=
  if j < span I then (normalize (first I d) j).eval y w
  else (normalize (second I d) (j-span I)).eval
    (fun i => w (terminal (first I d) i)) (fun k => w (span I+k))

/-- Auxiliary. -/
def check (j : ℕ) (b : Bool) : Prop := ∀ i, comparison I d i = j → b = y i

/-- Auxiliary. -/
def ok (j : ℕ) (w : Stream) := check I d y j (w j)

lemma step_congr (j : ℕ) (w w' : Stream) (h : ∀ i < j, w i = w' i) :
    step I d y j w = step I d y j w' := by
  unfold step
  split
  · exact Rule.congr (by simp) fun _ _ he => h _ (causal _ he)
  · apply Rule.congr
    · intro i _
      have := (fits I d i).2.1
      exact h _ (by omega)
    · intro t a he
      have := causal _ he
      exact h _ (by omega)

lemma ok_congr (j : ℕ) (w w' : Stream) (h : ∀ i ≤ j, w i = w' i) :
    ok I d y j w ↔ ok I d y j w' := by rw [ok,ok,h j le_rfl]

lemma run_step (j : ℕ) : step I d y j (run I d y) = run I d y j := by
  unfold step
  split
  · rw [run, ite_eq_left (by assumption), ← normalize_eval (first I d) y j]
    apply Rule.congr (by simp)
    intro t a he
    have := causal _ he
    simp [run, show a < span I by omega]
  · have hin : (fun i => run I d y (terminal (first I d) i)) = mid I d y := by
      funext i
      simp [run, (fits I d i).2.1,terminal_value,mid]
    have he : (fun k => run I d y (span I+k)) = values (second I d) (mid I d y) := by
      funext k; simp [run]
    rw [hin, he, normalize_eval, run, ite_eq_right (by omega)]

lemma template_run : template (step I d y) = run I d y := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    exact (template_eq (step_congr I d y) j).trans
      ((step_congr I d y j _ _ ih).trans (run_step I d y j))

/-- Auxiliary. -/
def Pass (k : ℕ) := ∀ i, comparison I d i < k → last I d y i = y i

lemma output_value (i : Fin n) : run I d y (comparison I d i) = last I d y i := by
  simp [comparison,run,terminal_value,last]

/-- Paper: `lem:prefix`.

[Final Version, First obstruction, p. 4](../../paper/PCP-for-PPAD-final.pdf#page=4) -/
theorem prefix_iff (k : ℕ) :
    (∃ w, ValidPrefix (step I d y) (ok I d y) k w) ↔ Pass I d y k := by
  rw [exists_validPrefix_iff (step_congr I d y) (ok_congr I d y), template_run]
  constructor
  · intro h i hi
    rw [← output_value]
    exact h _ hi i rfl
  · rintro h _ hj i rfl
    exact (output_value I d y i).trans (h i hj)

/-- Paper: `lem:prefix`.

[Final Version, First obstruction, p. 4](../../paper/PCP-for-PPAD-final.pdf#page=4) -/
def cut := Nat.findGreatest (fun k => ∀ i, comparison I d i < k → last I d y i = y i) (height I)

lemma cut_le : cut I d y ≤ height I := Nat.findGreatest_le _

lemma pass_cut : Pass I d y (cut I d y) := by
  unfold cut Pass
  exact Nat.findGreatest_spec (P := fun k => ∀ i, comparison I d i < k → last I d y i = y i)
    (Nat.zero_le _) (by simp)

lemma pass_iff {k : ℕ} (hk : k ≤ height I) : Pass I d y k ↔ k ≤ cut I d y := by
  constructor
  · intro h
    exact Nat.le_findGreatest hk h
  · exact fun h i hi => pass_cut I d y i (hi.trans_le h)

/-- Paper: `lem:prefix`.

[Final Version, First obstruction, p. 4](../../paper/PCP-for-PPAD-final.pdf#page=4) -/
theorem completion : cut I d y = height I ↔ last I d y = y := by
  rw [le_antisymm_iff, and_iff_right (cut_le I d y), ← pass_iff I d y le_rfl]
  exact ⟨fun h => funext fun i => h i (fits I d i).2.2, fun h _ _ => congrFun h _⟩

/-- Paper: `lem:prefix`.

[Final Version, First obstruction, p. 4](../../paper/PCP-for-PPAD-final.pdf#page=4) -/
theorem obstruction (h : cut I d y < height I) :
    ∃ i, comparison I d i = cut I d y ∧ last I d y i ≠ y i := by
  have h₀ := (prefix_iff I d y _).mpr (pass_cut I d y)
  have h₁ : ¬ ∃ w, ValidPrefix (step I d y) (ok I d y) (cut I d y + 1) w := by
    rw [prefix_iff, pass_iff I d y h]
    omega
  have hf := first_obstruction (step_congr I d y) (ok_congr I d y) h₀ h₁
  rw [template_run, ok, check] at hf
  push Not at hf
  obtain ⟨i,hi,he⟩ := hf
  exact ⟨i,hi,by rwa [← output_value, hi]⟩

/-- The two coordinates are content and occupation.
Paper: `def:prefixes`.

[Final Version, Computed prefixes, p. 4](../../paper/PCP-for-PPAD-final.pdf#page=4) -/
abbrev Tape := ℕ → Bool × Bool

/-- Auxiliary. -/
def take (k : ℕ) (v : Stream) : Tape := fun j =>
  if perm I d j < k then (v (perm I d j),true) else (false,false)

/-- Auxiliary. -/
def full (x : Word n) := take I forward (height I) (run I forward x)

/-- Auxiliary. -/
def input (A : Tape) : Word n := fun i => (A (start i)).1

/-- Auxiliary. -/
def output (A : Tape) : Word n := fun i => (A (terminal I.S i)).1

@[simp] lemma input_full (x : Word n) : input (full I x) = x := by
  funext i
  have h := (fits I forward i).1
  have hh : start i < height I := by unfold height; omega
  simp [input,full,take,perm,hh,run,h,input_value]

@[simp] lemma output_full (x : Word n) : output I (full I x) = I.toEOL.S x := by
  funext i
  have h : terminal I.S i < span I := (fits I forward i).2.1
  have hh : terminal I.S i < height I := by unfold height; omega
  simp [output,full,take,perm,hh,run,h,first,terminal_value,EOLCircuitInstance.toEOL]

/-- At completion the two physical arrays coincide, including all relays.
Paper: `lem:prefix`.

[Final Version, First obstruction, p. 4](../../paper/PCP-for-PPAD-final.pdf#page=4) -/
theorem reconstruction_full (h : I.toEOL.S (I.toEOL.P y) = y) :
    take I reconstruction (height I) (run I reconstruction y) = full I (I.toEOL.P y) := by
  funext j
  have he : mid I forward (I.toEOL.P y) = y := h
  simp only [full,take,perm_lt]
  split
  · have hr : mid I reconstruction y = I.toEOL.P y := rfl
    have hj : j < height I := by assumption
    by_cases hj₁ : j < span I
    · simp [run, perm, hr, hj₁, first, second]
    · have hlt : j - span I < span I := by unfold height at hj; omega
      simp [run, perm, he, hj₁, hj, hlt, first, second]
  · rfl

end PcpForPpad.Macro
