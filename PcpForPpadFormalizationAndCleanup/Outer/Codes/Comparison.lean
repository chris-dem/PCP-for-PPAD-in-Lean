import PcpForPpadFormalizationAndCleanup.Outer.Codes.Proximity

namespace PcpForPpad.Outer
open Walk Finset
open scoped BigOperators
noncomputable section

variable {V D U K : Type} [Field K] [Fintype D]
  {l δ C : ℝ} (A : Direction V D U K)

namespace Direction

/-- Auxiliary. -/
def Valid (x : Grid V D U K) :=
  ∀ v, (∀ j, (A.code v.1).joint (transpose (x v) j)) ∧ ∀ i, x v i = A.suggest x v i

/-- Auxiliary. -/
def lineError (J : Set D) (x : Grid V D U K) (s : Part) : Set V :=
  {v | (s = 0 ∨ s = A.flip 0) ∧ ∃ j ∈ J, ∃ k ∈ J,
    transpose (x (s,v)) j ≠ transpose (x (s,v)) k}

/-- Auxiliary. -/
def mismatch (J : Set D) (x : Grid V D U K) := {v | ∃ s, v ∈ A.lineError J x s}

variable [Fintype V] [Nonempty V] [Nonempty D]

/-- At the two ends of a systematic line, compare all columns in the
selected set. The cost of the gap is independent of the number compared.
Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem line_gap (hp : ∀ s, (A.step s).Contracts l) (hl : 0 ≤ l)
    (hd : ∀ s, Separated (A.code s).valid δ) (J : Set D)
    {x : Grid V D U K} (hx : A.Valid x) (h : (A.mismatch J x).Nonempty) :
    (δ-l)/4 ≤ density (A.mismatch J x) := by
  let S := A.lineError J x
  let p := 𝔼 s, density (S s)
  have pos : 0 < p := by
    obtain ⟨v,s,hs⟩ := h
    have eq : 4*p = ∑ t, density (S t) := by
      simpa [p,Part] using Fintype.card_mul_expect fun t => density (S t)
    have hpos := (positive_density (S s) ⟨v,hs⟩).trans_le
      (single_le_sum (f := fun t => density (S t)) (fun _ _ => density_nonneg _) (mem_univ s))
    linarith
  have bound : δ*p ≤ 4*p^2 + l*p := by
    refine le_trans ?_ (four_parts _ hp hl A.flip S)
    unfold p density
    rw [mul_expect]
    apply expect_le_expect
    intro s _
    rw [mul_expect]
    apply expect_le_expect
    intro v _
    by_cases hm : v ∈ S s
    · rw [hit, Set.indicator_of_mem hm,one_mul,mul_one]
      obtain ⟨hs,j,hj,k,hk,hne⟩ := hm
      apply (joint_distance (hd s) _ _ ((hx (s,v)).1 j) ((hx (s,v)).1 k) hne).trans
      change _ ≤ density {i | A.step s i v ∈ S (A.flip s)}
      apply density_mono
      intro i hi
      have hs' : A.flip s = 0 ∨ A.flip s = A.flip 0 := by
        rcases hs with rfl|rfl
        · exact Or.inr rfl
        · exact Or.inl (A.reverse _)
      refine ⟨hs',j,hj,k,hk,fun he => hi ?_⟩
      change x (s,v) i j = x (s,v) i k
      rw [(hx _).2 i]
      exact congrArg (A.pull s i) (congrFun he i)
    · simp [hit,hm]
  have low : (δ-l)/4 ≤ p := le_of_mul_le_mul_right (by nlinarith) pos
  exact low.trans (expect_le univ_nonempty fun s _ => density_mono fun _ hv => ⟨s,hv⟩)

end Direction

namespace Square
variable (S : Square V D U K) (J : Set D)

/-- Auxiliary. -/
def duplicateErrors (x : Grid V D U K) :=
  S.A.mismatch J x ∪ S.B.mismatch J (transposed x)

/-- Auxiliary. -/
def jointReject (x : Grid V D U K) := S.reject x ∪ S.duplicateErrors J x

lemma directions {x : Grid V D U K} (hx : S.Exact x) :
    S.A.Valid x ∧ S.B.Valid (transposed x) := by
  have h (v) : S.checks.valid v (x v) ∧ ∀ i, ¬S.checks.fails i v (x v) (x (S.checks.dst i v)) :=
    ⟨by by_contra hn; exact hx v (.inl hn),fun i hi => hx v (.inr ⟨i,hi⟩)⟩
  exact ⟨fun v => ⟨(h v).1.2,fun i => not_ne_iff.mp ((h v).2 (.inl i))⟩,
    fun v => ⟨(h v).1.1,fun j => not_ne_iff.mp ((h v).2 (.inr j))⟩⟩

omit [Fintype D] in
lemma unchanged {x y : Grid V D U K} {v : V} (he : ∀ s, x (s,v) = y (s,v))
    (h : v ∈ S.duplicateErrors J y) : v ∈ S.duplicateErrors J x := by
  rcases h with ⟨s,hs⟩|⟨s,hs⟩
  · exact Or.inl ⟨s,by simpa only [Direction.lineError,Set.mem_ofPred,he] using hs⟩
  · exact Or.inr ⟨s,by simpa only [Direction.lineError,Set.mem_ofPred,transposed,he] using hs⟩

omit [Fintype D] in
/-- Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem rectangle {x : Grid V D U K} (hx : S.duplicateErrors J x = ∅)
    (i j k t : D) (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (ht : t ∈ J) (v : V) :
    x (0,v) i j = x (0,v) k t := by
  have h : v ∉ S.duplicateErrors J x := by simp [hx]
  have a : transpose (x (0,v)) j = transpose (x (0,v)) t :=
    Classical.byContradiction fun hn => h (.inl ⟨0,.inl rfl,j,hj,t,ht,hn⟩)
  have b : x (0,v) i = x (0,v) k :=
    Classical.byContradiction fun hn => h (.inr ⟨0,.inl rfl,i,hi,k,hk,hn⟩)
  exact (congrFun a i).trans (congrFun b t)

variable [Fintype V] [Nonempty V] [Nonempty D]

/-- A repaired exact table that still fails a duplication test must fail
on a positive fraction of packed centres, even for a single bad line.
Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem duplicate_proximity (hc : 0 < C) (hl : 0 ≤ l) (hb : l ≤ 1/(8*C))
    (ha : ∀ s, (S.A.step s).Contracts l) (hb' : ∀ s, (S.B.step s).Contracts l)
    (ht : ∀ s, Agreement (S.A.code s) (S.B.code s) U C)
    (da : ∀ s, Separated (S.A.code s).valid δ) (db : ∀ s, Separated (S.B.code s).valid δ)
    (x : Grid V D U K) (hs : density (S.jointReject J x) < 1/(64*C*Fintype.card D))
    (hm : (1+4*(1+4*Fintype.card D))*density (S.jointReject J x) < (δ-l)/4) :
    ∃ y, S.Exact y ∧ S.duplicateErrors J y = ∅ ∧
      dist x y ≤ 4*(1+4*Fintype.card D)*density (S.jointReject J x) := by
  have hsub : density (S.reject x) ≤ density (S.jointReject J x) :=
    density_mono Set.subset_union_left
  obtain ⟨y,hy,he⟩ := S.proximity hc hl hb ha hb' ht x (hsub.trans_lt hs)
  have hd := he.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
  refine ⟨y,hy,?_,hd⟩
  have small : density (S.duplicateErrors J y) < (δ-l)/4 := by
    let T := {v | ∃ s, x (s,v) ≠ y (s,v)}
    have sub : S.duplicateErrors J y ⊆ S.jointReject J x ∪ T := by
      intro v hv
      by_cases h : v ∈ T
      · exact Or.inr h
      · exact Or.inl (.inr (S.unchanged J (fun s => Classical.byContradiction fun e => h ⟨s,e⟩) hv))
    have ht' := (density_mono sub).trans (density_union _ _)
    change density T ≤ _ at hd
    linarith
  by_contra hn
  obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr hn
  obtain ⟨ha',hb''⟩ := S.directions hy
  rcases hv with a|b
  · exact small.not_ge ((S.A.line_gap ha hl da J ha' ⟨v,a⟩).trans
      (density_mono Set.subset_union_left))
  · exact small.not_ge ((S.B.line_gap hb' hl db J hb'' ⟨v,b⟩).trans
      (density_mono Set.subset_union_right))

end Square
end
end PcpForPpad.Outer
