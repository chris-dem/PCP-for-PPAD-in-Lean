import PcpForPpadFormalizationAndCleanup.Outer.Codes.Local
import PcpForPpadFormalizationAndCleanup.Complexity.Primitives

namespace PcpForPpad.Outer
open Walk Finset Charged
open Cslib.Algorithms.Lean
open scoped BigOperators

variable {K D U : Type} [Field K] [Fintype D] {n : ℕ}

namespace LocalCode
variable (C : LocalCode D K) (e : Fin n ≃ D)

/-- Auxiliary. -/
def equations (T : List (Fin n)) (x : D → K) : List (Row K n) :=
  (C.checks.map fun a => (a ∘ e,0)) ++
    T.map (fun i => (fun j => if i = j then 1 else 0,x (e i)))

lemma equations_iff (T : List (Fin n)) (x y : D → K) :
    solves (C.equations e T x) (y ∘ e) ↔ C.valid y ∧ ∀ i ∈ T, y (e i) = x (e i) := by
  simp only [solves,equations,List.forall_mem_append,List.forall_mem_map,valid]
  constructor
  · intro h
    constructor
    · intro a ha
      rw [← Equiv.sum_comp e (fun j => a j * y j)]
      simpa [Charged.residual] using h.1 a ha
    · intro i hi
      simpa [Charged.residual,ite_mul,sub_eq_zero] using h.2 i hi
  · rintro ⟨h,ht⟩
    constructor
    · intro a ha
      simpa [Charged.residual] using (Equiv.sum_comp e (fun j => a j * y j)).trans (h a ha)
    · intro i hi
      simp [Charged.residual,ite_mul,ht i hi]

variable [DecidableEq K] (B : ℕ)

/-- Scalar completion on the retained indices. A failed solve defaults to zero.
Paper: `lem:outer-decoder`.

[Final Version, Joint row decoding, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
def complete (T : List (Fin n)) (x : D → K) : D → K :=
  ((solve B (C.equations e T x)).ret.getD 0) ∘ e.symm

/-- Paper: `lem:outer-decoder`.

[Final Version, Joint row decoding, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem complete_spec (T : List (Fin n)) (x y : D → K) (h : C.valid y)
    (ht : ∀ i ∈ T, y (e i) = x (e i)) :
    C.valid (C.complete e B T x) ∧ ∀ i ∈ T, C.complete e B T x (e i) = x (e i) := by
  let rs := C.equations e T x
  obtain ⟨hs,hv,_⟩ := solve_spec B rs
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (hs.mpr ⟨y ∘ e,
    (C.equations_iff e T x y).mpr ⟨h,ht⟩⟩)
  apply (C.equations_iff e T _ _).mp
  unfold complete
  rw [show C.equations e T x = rs from rfl,hz]
  simpa [Function.comp_def] using hv z hz

/-- Auxiliary. -/
def attempt (x : D → U → K) (T : List (Fin n)) : D → U → K :=
  fun i u => C.complete e B T (fun j => x j u) i

variable [Fintype U]

/-- Auxiliary. -/
def usable (k : ℕ) (x y : D → U → K) : Bool :=
  (decide (hammingDist y x < k)) && C.checks.all fun a =>
    decide (∀ u, ∑ i, a i * y i u = 0)

lemma usable_iff (k : ℕ) (x y : D → U → K) : C.usable k x y ↔
    hammingDist y x < k ∧ C.joint y := by
  simp only [usable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,joint,valid]
  exact and_congr_right fun _ => ⟨fun h u a ha => h a ha u, fun h a ha u => h u a ha⟩

/-- Auxiliary. -/
def retained (n k : ℕ) := (List.finRange n).sublists.filter fun T => decide (n - T.length < k)

/-- The integer threshold is the ceiling of half the minimum distance.
Paper: `lem:outer-decoder`.

[Final Version, Joint row decoding, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
def decode (k : ℕ) (x : D → U → K) : D → U → K :=
  ((retained n k).findSome? fun T =>
    let y := C.attempt e B x T
    if C.usable k x y then some y else none).getD 0

omit [Field K] in
lemma threshold_iff [Nonempty D] {δ : ℝ} (x y : D → U → K) :
    hammingDist x y < ⌈δ/2 * Fintype.card D⌉₊ ↔ density {i | x i ≠ y i} < δ/2 := by
  rw [Nat.lt_ceil,density_card,div_lt_iff₀ (by positivity : 0 < (Fintype.card D : ℝ))]
  rfl

omit [Field K] in
lemma retained_correct {k : ℕ} (x y : D → U → K) (h : hammingDist y x < k) :
    ∃ T ∈ retained n k, ∀ i, i ∈ T ↔ y (e i) = x (e i) := by
  let T := (List.finRange n).filter (fun i => decide (y (e i) = x (e i)))
  have ht (i) : i ∈ T ↔ y (e i) = x (e i) := by simp [T]
  have sub : T.Sublist (List.finRange n) := List.filter_sublist
  refine ⟨T,List.mem_filter.mpr ⟨List.mem_sublists.mpr sub,decide_eq_true ?_⟩,ht⟩
  have hc : T.length = (univ.filter fun i => y i = x i).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).sublist sub)]
    exact card_equiv e (by intro i; simp [ht])
  have he := card_filter_add_card_filter_not (s := univ) (fun i => y i = x i)
  rw [card_univ, ← Fintype.card_congr e,Fintype.card_fin] at he
  rw [← hc] at he
  change T.length + hammingDist y x = n at he
  omega

lemma first_pass {α β : Type} (f : α → Option β) (xs : List α) (y : β)
    (hy : ∃ t ∈ xs, f t = some y) (hu : ∀ t z, f t = some z → z = y) :
    xs.findSome? f = some y := by
  induction xs with
  | nil => simp at hy
  | cons a xs ih =>
    cases h : f a with
    | none =>
      rw [List.findSome?_cons,h]
      apply ih
      obtain ⟨t,ht,he⟩ := hy
      rcases List.mem_cons.mp ht with rfl|ht
      · simp [h] at he
      exact ⟨_,ht,he⟩
    | some z => simp [h,hu a z h]

/-- Every solution is checked against the entire received row vector. The
guarantee counts one erroneous row regardless of how many components changed.
Paper: `lem:outer-decoder`.

[Final Version, Joint row decoding, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem decode_correct [Nonempty D] {δ : ℝ} (hd : Separated C.valid δ)
    (x y : D → U → K) (hy : C.joint y) (h : density {i | x i ≠ y i} < δ/2) :
    C.decode e B ⌈δ/2 * Fintype.card D⌉₊ x = y := by
  let k := ⌈δ/2 * Fintype.card D⌉₊
  have near : hammingDist y x < k :=
    (threshold_iff _ _).mpr (by simpa only [ne_comm] using h)
  let f := fun T => if C.usable k x (C.attempt e B x T) then some (C.attempt e B x T) else none
  have unique (z : D → U → K) (hz : C.joint z)
      (hzx : density {i | z i ≠ x i} < δ/2) : z = y := by
    by_contra hn
    have low := joint_distance hd _ _ hz hy hn
    have high := density_union {i | z i ≠ x i} {i | x i ≠ y i}
    have hs : {i | z i ≠ y i} ⊆ {i | z i ≠ x i} ∪ {i | x i ≠ y i} := by
      intro i hi
      by_cases he : z i = x i
      · exact Or.inr fun e' => hi (he.trans e')
      · exact Or.inl he
    linarith [density_mono hs]
  suffices (retained n k).findSome? f = some y by
    change ((retained n k).findSome? f).getD 0 = y
    rw [this]; rfl
  apply first_pass
  · obtain ⟨T,hT,ht⟩ := retained_correct e x y near
    have s (u : U) := C.complete_spec e B T (fun i => x i u) (fun i => y i u)
      (hy u) (fun i hi => congrFun ((ht i).mp hi) u)
    have he : C.attempt e B x T = y := by
      apply unique _ (fun u => (s u).1)
      apply lt_of_le_of_lt (density_mono _) h
      intro i hi eq
      obtain ⟨j,rfl⟩ := e.surjective i
      exact hi (funext fun u => (s u).2 j ((ht j).mpr eq.symm))
    exact ⟨T,hT,by simp [f,he,usable_iff,hy,near]⟩
  · intro T z he
    unfold f at he
    split at he
    · rename_i hpass
      cases he
      obtain ⟨hdist,hvalid⟩ := (C.usable_iff _ _ _).mp hpass
      exact unique _ hvalid ((threshold_iff _ _).mp hdist)
    · contradiction

omit [Fintype D] in
/-- Paper: `lem:outer-decoder`.

[Final Version, Joint row decoding, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem solve_budget (k : ℕ) (x : D → K) : (retained n k).length ≤ 2^n ∧
    ∀ T ∈ retained n k, (solve B (C.equations e T x)).time ≤
      8*B*(C.checks.length+n+1)*n^2 + 4*B*(C.checks.length+n)*(n+1) := by
  constructor
  · unfold retained
    exact (List.length_filter_le _ _).trans_eq (by simp)
  intro T ht
  have hlen : T.length ≤ n := by
    simpa using (List.mem_sublists.mp (List.mem_filter.mp ht).1).length_le
  apply (solve_spec B _).2.2.trans
  simp only [equations,List.length_append,List.length_map]
  gcongr

end LocalCode
end PcpForPpad.Outer
