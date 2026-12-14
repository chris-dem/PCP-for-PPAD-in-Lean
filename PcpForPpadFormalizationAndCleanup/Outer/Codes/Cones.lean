import PcpForPpadFormalizationAndCleanup.Expanders.Mixing
import PcpForPpadFormalizationAndCleanup.Complexity.Primitives

namespace PcpForPpad.Outer
open Walk Finset
open scoped BigOperators
open Cslib.Algorithms.Lean
noncomputable section

variable {V D X : Type} [Fintype D] (P : Walk V D)

/-- Auxiliary. -/
def nextSet (δ : ℝ) (S : Set V) := P.heavy S (δ/2) ∪ P.back.heavy S (δ/2)

/-- Auxiliary. -/
def reads : Walk V (Bool × D) := fun i => if i.1 then P i.2 else P.back i.2

/-- Auxiliary. -/
def step (rule : (Bool × D → X) → X) (x : V → X) (v : V) :=
  rule fun i => x (reads P i v)

/-- Auxiliary. -/
def agrees (S : Set V) (x y : V → X) := ∀ v, v ∉ S → x v = y v

/-- Auxiliary. -/
def confines (rule : (Bool × D → X) → X) (δ : ℝ) (y : V → X) :=
  ∀ S x, agrees S x y → agrees (nextSet P δ S) (step P rule x) y

variable {P} {δ l : ℝ} {y : V → X} {rule : (Bool × D → X) → X}

omit [Fintype D] in
lemma local_reads (P : Walk V D) (rule : (Bool × D → X) → X) (q : ℕ) {x z : V → X} (v : V)
    (h : ∀ i, x ((reads P).power q i v) = z ((reads P).power q i v)) :
    (step P rule)^[q] x v = (step P rule)^[q] z v := by
  induction q generalizing v with
  | zero => exact h Fin.elim0
  | succ q ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply congrArg rule
    funext j
    apply ih
    intro i
    simpa [power] using h (Fin.cons j i)

/-- Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem confines.iterate (h : confines P rule δ y) (S : Set V) (q : ℕ) (x : V → X)
    (hx : agrees S x y) :
    agrees ((nextSet P δ)^[q] S) ((step P rule)^[q] x) y := by
  induction q with
  | zero => exact hx
  | succ q ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact h _ _ ih

/-- Each target may have its own guesses. Equal addresses within a target
must receive equal guesses.
Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem confines.cone (h : confines P rule δ y) (S : Set V) (q : ℕ) (v : V)
    (hv : v ∉ (nextSet P δ)^[q] S)
    (guess : (Fin q → Bool × D) → X)
    (same : ∀ i j, (reads P).power q i v = (reads P).power q j v → guess i = guess j)
    (good : ∀ i, (reads P).power q i v ∉ S → guess i = y ((reads P).power q i v)) :
    ∃ x : V → X, agrees S x y ∧ (∀ i, x ((reads P).power q i v) = guess i) ∧
      ∀ z : V → X, (∀ i, z ((reads P).power q i v) = guess i) → (step P rule)^[q] z v = y v := by
  classical
  let addr := fun i => (reads P).power q i v
  let x := fun a => if ha : ∃ i, addr i = a then guess ha.choose else y a
  have hx : agrees S x y := by
    intro a ha
    unfold x
    split
    · rename_i he
      have e : addr he.choose = a := he.choose_spec
      exact (good he.choose (show addr he.choose ∉ S by rw [e]; exact ha)).trans (congrArg y e)
    · rfl
  have hi (i) : x (addr i) = guess i := by
    unfold x
    split
    · rename_i h'
      exact same _ _ h'.choose_spec
    · rename_i h'
      exact False.elim (h' ⟨i,rfl⟩)
  refine ⟨x,hx,hi,fun z hz => ?_⟩
  exact (local_reads P rule q v (x := z) (z := x)
    (fun i => (hz i).trans (hi i).symm)).trans (h.iterate S q x hx v hv)

/-- Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem cone_size (q : ℕ) :
    Fintype.card (Fin q → Bool × D) = (2 * Fintype.card D)^q := by simp

variable [Fintype V] [Nonempty V] [Nonempty D]

/-- Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem shrink (hp : P.Contracts l) (hd : 0 < δ) (hl : 0 ≤ l) (hb : l ≤ δ/16)
    (S : Set V) (hs : density S < δ/4) :
    density (nextSet P δ S) ≤ 2*l^2*density S/(δ/2-density S)^2 ∧
    density (nextSet P δ S) ≤ density S/2 := by
  have ht : density S < δ/2 := by linarith
  exact ⟨(density_union _ _).trans ((add_le_add (hp.count S ht)
    (hp.back.count S ht)).trans_eq (by ring)), hp.outer S hd hs hl hb⟩

/-- Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem shrink_rounds (hp : P.Contracts l) (hd : 0 < δ) (hl : 0 ≤ l) (hb : l ≤ δ/16)
    (S : Set V) (hs : density S < δ/4) (q : ℕ) :
    density ((nextSet P δ)^[q] S) ≤ density S / 2^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply',pow_succ,← div_div]
    exact (shrink hp hd hl hb _
      ((ih.trans (div_le_self (density_nonneg _) (one_le_pow₀ (by norm_num)))).trans_lt hs)).2.trans
      (div_le_div_of_nonneg_right ih (by norm_num))

/-- Auxiliary. -/
def rounds (V : Type) [Fintype V] := Nat.clog 2 (Fintype.card V) + 1

/-- Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem confines.recover (h : confines P rule δ y) (hp : P.Contracts l)
    (hd : 0 < δ) (hl : 0 ≤ l) (hb : l ≤ δ/16)
    (S : Set V) (hs : density S < δ/4) (x : V → X) (hx : agrees S x y) :
    (step P rule)^[rounds V] x = y := by
  classical
  funext v
  apply h.iterate S _ x hx
  intro hv
  have e := shrink_rounds hp hd hl hb S hs (rounds V)
  let T := (nextSet P δ)^[rounds V] S
  have pos : 1 ≤ (univ.filter (· ∈ T)).card :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have lt : Fintype.card V < 2 ^ rounds V := by
    rw [rounds,pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card V)
    have := Fintype.card_pos (α := V)
    omega
  change density T ≤ _ at e
  rw [density_card,density_card,div_right_comm] at e
  have e' := (le_div_iff₀ (by positivity)).mp
    ((div_le_div_iff_of_pos_right (by positivity : 0 < (Fintype.card V : ℝ))).mp e)
  have he : (univ.filter (· ∈ T)).card * 2^rounds V ≤ (univ.filter (· ∈ S)).card :=
    by exact_mod_cast e'
  exact lt.not_ge (le_trans (by simpa using Nat.mul_le_mul_right (2^rounds V) pos)
    (he.trans ((card_filter_le _ _).trans_eq card_univ)))

omit [Fintype D] [Nonempty V] [Nonempty D] in
/-- One synchronous array pass charges one local call per site.
Paper: `lem:outer-correction`.

[Final Version, Synchronous correction, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem correction_cost (rule : (Bool × D → X) → X) (P : Walk V D) (B q : ℕ) (x : V → X) :
    let pass := fun z => (⟨step P rule z,Fintype.card V * B⟩ : TimeM ℕ (V → X))
    (Charged.loop pass q x).ret = (step P rule)^[q] x ∧
    (Charged.loop pass q x).time ≤ q * (Fintype.card V * B) := by
  intro pass
  have h := Charged.loop_spec (step := pass) (P := fun _ => True) (B := Fintype.card V * B)
    (fun _ _ => ⟨trivial,le_rfl⟩) q x trivial
  exact ⟨h.1,h.2.2⟩

end
end PcpForPpad.Outer
