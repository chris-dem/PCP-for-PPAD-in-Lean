import PcpForPpadFormalizationAndCleanup.Expanders.Mixing
import PcpForPpadFormalizationAndCleanup.Cost

/-! A tape draws a fresh label and auxiliary seed at each observation.
The starting vertex is averaged separately, outside the per-site tape. -/
namespace PcpForPpad
open Finset
open scoped BigOperators
noncomputable section
namespace Walk
variable {V D U B : Type} [Fintype V] [Fintype D] [Fintype U] [Fintype B]
variable {n : ℕ} (P : Walk V D)

/-- Auxiliary. -/
abbrev Tape (D U : Type) (n : ℕ) := Fin n → D × U

/-- Auxiliary. The last label is unused. It makes every slot identical. -/
def position (i : Fin n) (w : Tape D U n) : Equiv.Perm V :=
  P.power i.val (fun j => (w ⟨j.val, j.isLt.trans i.isLt⟩).1)

omit [Fintype D] [Fintype U] in
/-- Uniform starts give uniform sites even with every label held fixed.
Paper: `lem:pathlaw`.

[Final Version, Walk marginals, p. 18](../../paper/PCP-for-PPAD-final.pdf#page=18) -/
theorem fixed_word (i : Fin n) (w : Tape D U n) (f : V → ℝ) :
    (𝔼 x, f (P.position i w x)) = 𝔼 x, f x :=
  Fintype.expect_equiv (P.position i w) _ f (fun _ => rfl)

/-- Paper: `lem:pathlaw`.

[Final Version, Walk marginals, p. 18](../../paper/PCP-for-PPAD-final.pdf#page=18) -/
def observe (i : Fin n) (f : V → U → ℝ) (p : V × Tape D U n) :=
  f (P.position i p.2 p.1) (p.2 i).2

/-- Auxiliary. -/
def smooth (f : V → U → ℝ) (x : V) := 𝔼 u, f x u

omit [Fintype V] [Fintype D] [Fintype U] in
lemma at_zero (f : V → U → ℝ) (x : V) (w : Tape D U (n+1)) :
    P.observe 0 f (x,w) = f x (w 0).2 := rfl

omit [Fintype V] [Fintype D] [Fintype U] in
lemma at_succ (i : Fin n) (f : V → U → ℝ) (x : V) (d : D × U) (w : Tape D U n) :
    P.observe i.succ f (x,Fin.cons d w) = P.observe i f (P d.1 x,w) := by
  simp [observe, position, power]
  congr 3

lemma first_draw (f : Tape D U (n+1) → ℝ) :
    (𝔼 w, f w) = 𝔼 d, 𝔼 u, 𝔼 w, f (Fin.cons (d,u) w) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => D × U)
  rw [← Fintype.expect_equiv e (f ∘ e) f (fun _ => rfl), expect_pair, expect_pair]
  rfl

variable [Nonempty D] [Nonempty U]

omit [Fintype V] in
/-- At a prescribed start the marginal is a powered walk.
Paper: `lem:pathlaw`.

[Final Version, Walk marginals, p. 18](../../paper/PCP-for-PPAD-final.pdf#page=18) -/
theorem conditional_mean (i : Fin n) (f : V → U → ℝ) (x : V) :
    (𝔼 w, P.observe i f (x,w)) = (P.power i.val).avg (smooth f) x := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [first_draw]
    cases i using Fin.cases with
    | zero =>
      simp [at_zero]
      exact congrFun (P.power_zero (smooth f)).symm x
    | succ i =>
      simp only [at_succ, ih, Fintype.expect_const, Fin.val_succ, power_succ]
      rfl

/-- Paper: `lem:pathlaw`.

[Final Version, Walk marginals, p. 18](../../paper/PCP-for-PPAD-final.pdf#page=18) -/
theorem marginal (i : Fin n) (f : V → U → ℝ) :
    (𝔼 p, P.observe i f p) = 𝔼 x, smooth f x := by
  rw [expect_pair]
  simp only [conditional_mean, stationary]

/-- Paper: `lem:pathlaw`.

[Final Version, Walk marginals, p. 18](../../paper/PCP-for-PPAD-final.pdf#page=18) -/
theorem two_times (i j : Fin n) (h : i < j) (f g : V → U → ℝ) :
    (𝔼 p, P.observe i f p * P.observe j g p) =
      𝔼 x, smooth f x * (P.power (j.val-i.val)).avg (smooth g) x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [expect_pair]
    simp only [first_draw]
    cases j using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero i h)
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        simp only [at_zero, Fin.cons_zero, at_succ, ← mul_expect, conditional_mean,
          ← expect_mul, Fin.val_zero, Fin.val_succ]
        apply expect_congr rfl
        intro x _
        exact congrArg (fun z => smooth f x * z) (congrFun (P.power_succ j.val (smooth g)).symm x)
      | succ i =>
        simp only [at_succ, Fintype.expect_const, Fin.val_succ]
        have e₀ : (P.power (j.val+1-(i.val+1))).avg (smooth g) =
            (P.power (j.val-i.val)).avg (smooth g) :=
          congrArg (fun k => (P.power k).avg (smooth g)) (by omega)
        rw [e₀]
        have e := ih i j (Fin.succ_lt_succ_iff.mp h)
        rw [expect_pair] at e
        refine Eq.trans ?_ e
        exact P.stationary (fun x => 𝔼 w, P.observe i f (x,w) * P.observe j g (x,w))

variable [Nonempty V] {P} {l C : ℝ}

lemma smooth_bound {f : V → U → ℝ} (hf : ∀ x u, f x u ^ 2 ≤ C) :
    spread (smooth f) ≤ C := by
  rw [spread_eq]
  apply (sub_le_self _ (sq_nonneg _)).trans
  apply expect_le univ_nonempty
  intro x _
  refine (square_mean_le (f x)).trans ?_
  exact expect_le univ_nonempty (fun u _ => hf x u)

/-- Distinct times have independent auxiliary draws, even on a loop.
Paper: `lem:pathlaw`.

[Final Version, Walk marginals, p. 18](../../paper/PCP-for-PPAD-final.pdf#page=18) -/
theorem Contracts.covariance (h : P.Contracts l) (hl : 0 ≤ l) (hC : 0 ≤ C)
    (F : Fin n → V → U → ℝ) (hf : ∀ i x u, F i x u ^ 2 ≤ C) (i j : Fin n) :
    |𝔼 p, dev (P.observe i (F i)) p * dev (P.observe j (F j)) p| ≤
      C * l ^ Nat.dist i.val j.val := by
  have off (a b : Fin n) (hab : a < b) :
      |𝔼 p, dev (P.observe a (F a)) p * dev (P.observe b (F b)) p| ≤
        C * l ^ Nat.dist a.val b.val := by
    rw [dev_mul, two_times _ _ _ hab, marginal, marginal, Nat.dist_eq_sub_of_le hab.le, mul_comm C]
    refine ((h.power hl _).bilinear (pow_nonneg hl _) _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hl _)
    rw [Real.sqrt_le_iff]
    exact ⟨hC, (mul_le_mul (smooth_bound (hf a)) (smooth_bound (hf b))
      (spread_pos _) hC).trans_eq (sq C).symm⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact off i j hij
  · rw [Nat.dist_self, pow_zero, mul_one]
    simp only [← sq]
    rw [show (𝔼 p, dev (P.observe i (F i)) p ^ 2) = spread (P.observe i (F i)) from rfl,
      abs_of_nonneg (spread_pos _), spread_eq]
    exact (sub_le_self _ (sq_nonneg _)).trans (expect_le univ_nonempty (fun p _ => hf i _ _))
  · simp_rw [mul_comm (dev (P.observe i (F i)) _), Nat.dist_comm i.val]
    exact off j i hij

lemma decay_sum (hl : 0 ≤ l) (hu : l < 1) (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, l ^ Nat.dist i.val j.val) ≤ n * ((1+l)/(1-l)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have tail : (∑ i : Fin n, l^(i.val+1)) ≤ l/(1-l) := by
      simp only [pow_succ', ← mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun i => l^i), range_eq_Ico]
      have h := mul_le_mul_of_nonneg_left
        (geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hl hu) hl
      simpa only [pow_zero, ← mul_div_assoc, mul_one] using h
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.dist_zero_left,
      Nat.dist_zero_right, Nat.dist_succ_succ, pow_zero, sum_add_distrib, Nat.cast_succ]
    have e : (1+l)/(1-l) = 1 + 2*(l/(1-l)) := by
      have : 0 < 1-l := by linarith
      field_simp; ring
    rw [add_mul, one_mul]
    linarith

/-- Auxiliary. -/
def batch (P : Walk V D) (F : Fin n → V → U → ℝ) (p : V × Tape D U n) :=
  𝔼 i, P.observe i (F i) p

omit [Nonempty V] in
lemma batch_mean (P : Walk V D) (F : Fin n → V → U → ℝ) :
    (𝔼 p, P.batch F p) = 𝔼 i, 𝔼 x, smooth (F i) x := by
  unfold batch
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => P.marginal _ _

/-- Paper: `lem:batch`.

[Final Version, Averaged sampling, p. 18](../../paper/PCP-for-PPAD-final.pdf#page=18) -/
theorem Contracts.batch_variance (h : P.Contracts l) (hl : 0 ≤ l) (hu : l < 1)
    (hC : 0 ≤ C) (hn : 0 < n) (F : Fin n → V → U → ℝ)
    (hf : ∀ i x u, F i x u ^ 2 ≤ C) :
    spread (P.batch F) ≤ C * (1+l) / ((1-l)*n) := by
  have he (p) : dev (P.batch F) p = 𝔼 i, dev (P.observe i (F i)) p := by
    unfold dev batch
    rw [expect_comm, expect_sub_distrib]
  have e : spread (P.batch F) =
      𝔼 i, 𝔼 j, 𝔼 p, dev (P.observe i (F i)) p * dev (P.observe j (F j)) p := by
    unfold spread
    simp only [he, sq, expect_mul_expect]
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  rw [e]
  apply le_trans (b := 𝔼 i : Fin n, 𝔼 j : Fin n, C * l ^ Nat.dist i.val j.val)
  · exact expect_le_expect fun i _ => expect_le_expect fun j _ =>
      (le_abs_self _).trans (h.covariance hl hC F hf i j)
  · simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← Finset.mul_sum,
      ← Finset.sum_div]
    have hn' : 0 < (n : ℝ) := by positivity
    have hu' : 0 < 1-l := by linarith
    refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (decay_sum hl hu n) hC) hn'.le) hn'.le) ?_
    exact le_of_eq (by field_simp)

omit [Nonempty V] in
lemma union_bound (S : B → Set V) : density {x | ∃ b, x ∈ S b} ≤ ∑ b, density (S b) := by
  unfold density
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  have hn (b) (_ : b ∈ univ) : 0 ≤ hit (S b) x := Set.indicator_nonneg (by intros; norm_num) _
  by_cases hx : ∃ b, x ∈ S b
  · obtain ⟨b,hb⟩ := hx
    apply le_trans _ (single_le_sum hn (mem_univ b))
    simp [hit, hb, show ∃ i, x ∈ S i from ⟨b,hb⟩]
  · simpa [hit, hx] using sum_nonneg hn

/-- Choose the sample count before the graph, observables and auxiliary alphabet.
All candidates are tested on the same tape.
Paper: `lem:batch`.

[Final Version, Averaged sampling, p. 18](../../paper/PCP-for-PPAD-final.pdf#page=18) -/
theorem confidence (m : ℕ) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hl : 0 ≤ l) (hu : l < 1) (hC : 0 ≤ C) :
    ∃ n : ℕ, 0 < n ∧ ∀ {V D U : Type} [Fintype V] [Fintype D] [Fintype U]
      [Nonempty V] [Nonempty D] [Nonempty U] (P : Walk V D), P.Contracts l →
      ∀ F : Fin m → Fin n → V → U → ℝ, (∀ b i x u, F b i x u ^ 2 ≤ C) →
      density {p | ∃ b, t ≤ |P.batch (F b) p - 𝔼 i, 𝔼 x, smooth (F b i) x|} < ε := by
  have hu' : 0 < 1-l := by linarith
  obtain ⟨q,hq⟩ := exists_nat_gt ((m:ℝ) * C * (1+l) / (ε*(1-l)*t^2))
  let n := q+1
  have hn : 0 < n := Nat.succ_pos _
  have bound : (m:ℝ) * (C * (1+l) / ((1-l)*n) / t^2) < ε := by
    have e := (div_lt_iff₀ (by positivity)).mp hq
    have en : (q:ℝ) ≤ n := by exact_mod_cast Nat.le_succ _
    have hb := e.trans_le (mul_le_mul_of_nonneg_right en (by positivity))
    field_simp
    linarith
  refine ⟨n,hn,?_⟩
  intro V D U _ _ _ _ _ _ P h F hf
  let S := fun b => {p | t ≤ |dev (P.batch (F b)) p|}
  have each (b) : density (S b) ≤ C * (1+l) / ((1-l)*n) / t^2 :=
    (deviation _ ht).trans (div_le_div_of_nonneg_right
      (h.batch_variance hl hu hC hn (F b) (hf b)) (sq_nonneg _))
  have union := (union_bound S).trans (sum_le_sum (fun b _ => each b))
  simp only [S, Set.mem_ofPred, dev, batch_mean, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at union
  exact union.trans_lt bound

/-- Auxiliary. Count the choices for a fixed start, before identifying repetitions. -/
lemma tape_card (D U : Type) [Fintype D] [Fintype U] (n : ℕ) :
    Fintype.card (Tape D U n) = Fintype.card D ^ n * Fintype.card U ^ n := by
  rw [power_card, Fintype.card_prod, mul_pow]

omit [Nonempty D] in
/-- Each slot may have its own finite choice set.
Paper: `lem:support`.

[Final Version, Tape support, p. 18](../../paper/PCP-for-PPAD-final.pdf#page=18) -/
theorem support_bound {Y : Type} [DecidableEq Y] (A : Fin n → Type) [∀ i, Fintype (A i)]
    (read : ((Fin n → D) × (∀ i, A i)) → Y) :
    (univ.image read).card ≤ Fintype.card D ^ n * ∏ i, Fintype.card (A i) := by
  apply card_image_le.trans
  rw [card_univ, Fintype.card_prod, power_card, Fintype.card_pi]

/-- Paper: `lem:support`.

[Final Version, Tape support, p. 18](../../paper/PCP-for-PPAD-final.pdf#page=18) -/
theorem polynomial_support {α : Type} (size : α → ℕ) (d n : ℕ) (a : Fin n → α → ℕ)
    (ha : ∀ i, PolySize (a i) size id) :
    PolySize (fun x => d^n * ∏ i, a i x) size id := by
  unfold PolySize at *
  choose p hp using ha
  refine ⟨Polynomial.C (d^n) * ∏ i, p i, fun x => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  exact Nat.mul_le_mul_left _ (prod_le_prod fun i _ => hp i x)

end Walk
end
end PcpForPpad
