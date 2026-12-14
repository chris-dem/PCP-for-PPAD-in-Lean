import PcpForPpadFormalizationAndCleanup.Outer.Codes.Cones
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Testing
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Decoder

namespace PcpForPpad.Outer
open Walk Finset

variable {V D U K C : Type} [Fintype D]

/-- Auxiliary. -/
def majority (x : D → Bool) : Bool :=
  decide (Fintype.card D < 2 * (univ.filter fun i => x i = true).card)

/-- Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem majority_correct [Nonempty D] (x : D → Bool) (b : Bool)
    (h : density {i | x i ≠ b} < 1/2) : majority x = b := by
  rw [density_card,div_lt_iff₀ (by positivity : 0 < (Fintype.card D : ℝ))] at h
  have he : 2 * (univ.filter fun i => x i ≠ b).card < Fintype.card D := by
    exact_mod_cast (show (2:ℝ) * (univ.filter fun i => x i ≠ b).card < Fintype.card D by
      simpa only [Set.mem_ofPred] using (show (2:ℝ) * (univ.filter
        (· ∈ {i | x i ≠ b})).card < Fintype.card D by linarith))
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => x i = true)
  rw [card_univ] at hc
  cases b <;> simp [majority] at he hc ⊢ <;> omega

/-- After parsing, none denotes a malformed symbol or noncanonical padding.
The output always uses the canonical branch.
Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
abbrev Symbol (D U C K : Type) := Option ((Part → D → U → K) × (C → Bool))

/-- Auxiliary. -/
def canonical (y : Packed V D (U → K)) (c : C → Bool) (v : V) : Symbol D U C K :=
  some (y v,c)

variable [Field K] [DecidableEq K] [Fintype U] {n : ℕ}

/-- Auxiliary. -/
def parse (x : Symbol D U C K) := x.getD (0,fun _ => false)

variable (P : Walk V D) (tw : D → Equiv.Perm (U → K)) (L : Bool → LocalCode D K)

/-- Auxiliary. -/
def checkedAxis : Axis V D (U → K) := ⟨P,tw,fun b => (L b).joint⟩

/-- Auxiliary. -/
def suggestions (x : Bool × D → Symbol D U C K) (s : Part) (i : D) : U → K :=
  let u := (parse (x (front s,i))).1 (opposite s) i
  if front s then (tw i).symm u else tw i u

variable (e : Fin n ≃ D) (B : ℕ)

/-- A single synchronous, total correction rule. Only the integer cutoff
and the public scalar checks enter the decoder.
Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
def correct (k : ℕ) (x : Bool × D → Symbol D U C K) : Symbol D U C K :=
  some (fun s => (L (front s)).decode e B k (suggestions tw x s),
    fun j => majority fun i => (parse (x (true,i))).2 j)

variable [Nonempty D] {δ : ℝ}

/-- Paper: `lem:outer-correction`, `lem:outer-uncertainty`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28)
[Final Version, Uncertainty shrinkage, p. 4](../../../paper/PCP-for-PPAD-final.pdf#page=4) -/
theorem correction_confines (hδ : δ ≤ 1) (hd : ∀ b, Separated (L b).valid δ)
    {y : Packed V D (U → K)} (hy : (checkedAxis P tw L).Exact y) (c : C → Bool) :
    confines P (correct tw L e B ⌈δ/2 * Fintype.card D⌉₊) δ (canonical y c) := by
  intro S x hx v hv
  let view := fun i => x (reads P i v)
  have light (b : Bool) : density {i | reads P (b,i) v ∈ S} < δ/2 := by
    cases b
    · exact lt_of_not_ge fun h => hv (Or.inr h)
    · exact lt_of_not_ge fun h => hv (Or.inl h)
  have good (i : Bool × D) (hi : reads P i v ∉ S) :
      parse (view i) = (y (reads P i v),c) := by
    unfold view
    rw [hx _ hi]
    rfl
  change correct tw L e B _ view = some (y v,c)
  apply congrArg some
  apply Prod.ext
  · funext s
    apply LocalCode.decode_correct _ _ _ (hd _) _ _ (hy.1 v s)
    apply lt_of_le_of_lt (density_mono _) (light (front s))
    intro i hi
    by_contra hb
    apply hi
    have eq := congrFun (hy.2 v s) i
    unfold suggestions
    rw [good (front s,i) hb]
    cases hs : front s <;> simpa [reads,checkedAxis,Axis.suggest,Axis.pull,Axis.walk,hs] using eq
  · funext j
    apply majority_correct
    apply lt_of_le_of_lt (density_mono _) ((light true).trans_le (by linarith))
    intro i hi
    by_contra hb
    exact hi (by rw [good (true,i) hb])

/-- Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem recover [Fintype V] [Nonempty V] {l : ℝ}
    (hδ : 0 < δ) (hu : δ ≤ 1) (hd : ∀ b, Separated (L b).valid δ)
    (hp : P.Contracts l) (hl : 0 ≤ l) (hb : l ≤ δ/16)
    {y : Packed V D (U → K)} (hy : (checkedAxis P tw L).Exact y) (c : C → Bool)
    (S : Set V) (hs : density S < δ/4) (x : V → Symbol D U C K)
    (hx : agrees S x (canonical y c)) :
    (step P (correct tw L e B ⌈δ/2 * Fintype.card D⌉₊))^[rounds V] x = canonical y c :=
  (correction_confines P tw L e B hu hd hy c).recover hp hδ hl hb S hs x hx

end PcpForPpad.Outer
