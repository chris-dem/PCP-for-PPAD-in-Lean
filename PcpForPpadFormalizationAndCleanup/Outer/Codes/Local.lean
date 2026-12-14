import PcpForPpadFormalizationAndCleanup.Expanders.Mixing
import PcpForPpadFormalizationAndCleanup.Expanders.Replica
import PcpForPpadFormalizationAndCleanup.Foundations.Hamming

namespace PcpForPpad.Outer
open Walk Finset
open scoped BigOperators Matrix

/-- Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
structure OuterParams where
  d₀ : ℕ
  degree : 16 ≤ d₀
  l₀ : ℝ
  base : 0 ≤ l₀ ∧ l₀ < 1/10000
  agreement : ℝ
  positive : 0 < agreement
  spectral : ℝ
  target : 0 < spectral ∧ spectral ≤ min (1/(8*agreement)) ((1/16)*(1/16-l₀)/16)

/-- Auxiliary. -/
noncomputable def delta (l : ℝ) := 1/16 * (1/16-l)

/-- Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem base_walk (mggGap : MGGNumericalRadius) :
    ∃ n : ℕ, 1 ≤ 16^n / 16 ∧ ∃ l : ℝ, 0 ≤ l ∧ l < 1/10000 ∧ 0 < delta l ∧
      ∀ s : ℕ, ∀ [NeZero s], ((mgg s).half.power n).Contracts l ∧
        Fintype.card (Torus s × (Fin n → Bool × Fin 8)) = 16^n * s^2 := by
  obtain ⟨n,hn,l,hl,hb,h⟩ := mgg_power mggGap
  refine ⟨n,by omega,l,hl,hb,by unfold delta; linarith,fun s _ => ⟨(h s).1,?_⟩⟩
  simp [Torus,ZMod.card,pow_two,mul_comm]

/-- Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
structure LocalCode (D K : Type) where
  checks : List (D → K)

variable {K D V U : Type} [Field K] [Fintype D]

/-- Auxiliary. -/
def LocalCode.valid (C : LocalCode D K) (x : D → K) :=
  ∀ c ∈ C.checks, ∑ i, c i * x i = 0

/-- Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
def LocalCode.joint (C : LocalCode D K) (x : D → U → K) :=
  ∀ u, C.valid fun i => x i u

/-- Auxiliary. -/
def Separated (P : (D → U) → Prop) (δ : ℝ) :=
  ∀ x y, P x → P y → x ≠ y → δ ≤ density {i | x i ≠ y i}

/-- Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem joint_distance {C : LocalCode D K} {δ : ℝ} (h : Separated C.valid δ) :
    Separated (C.joint (U := U)) δ := by
  intro x y hx hy he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hi
  exact (h _ _ (hx u) (hy u) (fun e => hu (congrFun e i))).trans
    (density_mono fun j hj e => hj (congrFun e u))

/-- Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem puncture {P : (D → U) → Prop} {δ : ℝ} (h : Separated P δ)
    {T : Set D} (ht : density Tᶜ < δ) {x y : D → U} (hx : P x) (hy : P y)
    (he : Set.EqOn x y T) : x = y := by
  by_contra hn
  exact ht.not_ge ((h _ _ hx hy hn).trans (density_mono fun _ hi hT => hi (he hT)))

variable {c : ℕ} (M : Matrix (Fin c) D K)

/-- Auxiliary. -/
def FullMinors := ∀ j : Fin c ↪ D, (M.submatrix id j).det ≠ 0

/-- Auxiliary. -/
def star : LocalCode D K := ⟨List.ofFn fun i => M i⟩

lemma star_valid (x : D → K) : (star M).valid x ↔ ∀ i, ∑ j, M i j * x j = 0 := by
  simp [LocalCode.valid,star]
  exact ⟨fun h i => h _ i rfl, by rintro h _ i rfl; exact h i⟩

/-- Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem star_distance [Nonempty D] (hc : c = Fintype.card D / 16) (hm : FullMinors M) :
    Separated (star M).valid (1/16) := by
  classical
  intro x y hx hy hne
  let S := univ.filter fun i => x i ≠ y i
  have large : c < S.card := by
    by_contra! h
    obtain ⟨T,hs,ht,he⟩ := exists_subsuperset_card_eq (subset_univ S) h
      (by rw [card_univ,hc]; omega)
    let e := (Fintype.equivFinOfCardEq (show Fintype.card T = c by simpa)).symm
    let j : Fin c ↪ D := e.toEmbedding.trans (Function.Embedding.subtype _)
    have hz : (M.submatrix id j) *ᵥ (fun i => x (j i) - y (j i)) = 0 := by
      funext i
      let f := fun a => M i a * (x a - y a)
      change (∑ b, f (e b)) = 0
      rw [Equiv.sum_comp e (fun b => f b.val),← T.sum_subtype (p := (· ∈ T)) (fun _ => Iff.rfl)]
      rw [sum_subset ht (by
        intro a _ ha
        have hxy : x a = y a := by by_contra hn; exact ha (hs (mem_filter.mpr ⟨mem_univ _,hn⟩))
        simp [f,hxy])]
      simp [f,mul_sub,sum_sub_distrib,(star_valid M x).mp hx i,(star_valid M y).mp hy i]
    have eq := Matrix.eq_zero_of_mulVec_eq_zero (hm j) hz
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
    obtain ⟨b,hb⟩ := e.surjective ⟨a,hs (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩
    have hj : j b = a := congrArg Subtype.val hb
    exact ha (sub_eq_zero.mp (by simpa only [hj,Pi.zero_apply] using congrFun eq b))
  rw [density_card]
  apply (le_div_iff₀ (by positivity : 0 < (Fintype.card D : ℝ))).mpr
  change _ ≤ (S.card : ℝ)
  have he : Fintype.card D ≤ 16 * S.card := by omega
  linarith [show (Fintype.card D : ℝ) ≤ 16 * S.card by exact_mod_cast he]


variable [Fintype V] [Nonempty V] [Nonempty D]

lemma positive_density {X : Type} [Fintype X] (S : Set X) (h : S.Nonempty) :
    0 < density S := by
  classical
  obtain ⟨x,hx⟩ := h
  have : Nonempty X := ⟨x⟩
  rw [density_card]
  exact div_pos (by exact_mod_cast card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
    (by positivity)

omit [Nonempty V] [Nonempty D] in
lemma at_stars {A : (D → U) → Prop} {δ : ℝ} (h : Separated A δ)
    (x y : V → D → U) (hx : ∀ a, A (x a)) (hy : ∀ a, A (y a)) :
    δ * density {a | x a ≠ y a} ≤ 𝔼 a, density {i | x a i ≠ y a i} := by
  unfold density
  rw [mul_expect]
  apply expect_le_expect
  intro a _
  by_cases ha : x a = y a
  · simp [hit,ha]
  · simpa [density,hit,ha] using h _ _ (hx a) (hy a) ha

/-- Auxiliary. -/
def bothStars (P : Walk V D) (A B : (D → U) → Prop) (x : V × D → U) :=
  (∀ a, A fun i => x (a,i)) ∧ ∀ b, B fun i => x ((P i).symm b,i)

/-- Count each edge at either endpoint, with labels retained throughout.
Paper: `lem:outer-local`.

[Final Version, Distance on labelled edges, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem whole_distance {P : Walk V D} {l δ : ℝ} (hp : P.Contracts l) (hl : 0 ≤ l)
    (hd : 0 ≤ δ) {A B : (D → U) → Prop} (ha : Separated A δ) (hb : Separated B δ) :
    Separated (bothStars P A B) (δ*(δ-l)) := by
  classical
  intro x y hx hy he
  let L : Set V := {a | (fun i => x (a,i)) ≠ (fun i => y (a,i))}
  let R : Set V := {b | (fun i => x ((P i).symm b,i)) ≠ (fun i => y ((P i).symm b,i))}
  let E : Set (V × D) := {u | x u ≠ y u}
  let m := max (density L) (density R)
  have hm : 0 < m := by
    obtain ⟨⟨a,i⟩,hi⟩ := Function.ne_iff.mp he
    exact (positive_density L ⟨a,fun e => hi (congrFun e i)⟩).trans_le (le_max_left _ _)
  have low : δ*m ≤ density E := by
    rw [show m = _ from rfl, mul_max_of_nonneg _ _ hd]
    apply max_le
    · refine (at_stars ha _ _ hx.1 hy.1).trans_eq ?_
      unfold density
      rw [expect_pair]
      rfl
    · refine (at_stars hb _ _ hx.2 hy.2).trans_eq ?_
      unfold density
      rw [expect_pair,expect_comm, expect_comm (f := fun a i => hit E (a,i))]
      exact expect_congr rfl fun i _ =>
        Fintype.expect_equiv (P i).symm _ (fun a => hit E (a,i)) (fun _ => rfl)
  have high : density E ≤ m*m + l*m := by
    apply le_trans (b := 𝔼 a, hit L a * P.avg (hit R) a)
    · unfold density avg
      rw [expect_pair]
      apply expect_le_expect
      intro a _
      rw [mul_expect]
      apply expect_le_expect
      intro i _
      by_cases h : (a,i) ∈ E
      · have hL : a ∈ L := fun e => h (congrFun e i)
        have hR : P i a ∈ R := fun e => h (by simpa using congrFun e i)
        simp [hit,h,hL,hR]
      · simp [hit,h,Set.indicator]
        split_ifs <;> norm_num
    · apply (hp.edges hl _ _).trans
      have prod : density L * density R ≤ m*m :=
        mul_le_mul (le_max_left _ _) (le_max_right _ _) (density_nonneg _) hm.le
      exact add_le_add prod (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt prod).trans_eq (Real.sqrt_mul_self hm.le)) hl)
  have hdm : δ-l ≤ m := le_of_mul_le_mul_right (by nlinarith) hm
  exact (mul_le_mul_of_nonneg_left hdm hd).trans low

end PcpForPpad.Outer
