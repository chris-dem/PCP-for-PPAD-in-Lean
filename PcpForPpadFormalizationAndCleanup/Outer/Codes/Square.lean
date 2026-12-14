import PcpForPpadFormalizationAndCleanup.Outer.Codes.Greedy
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Stability
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Tensor

namespace PcpForPpad.Outer
open Walk Finset Repair
open scoped BigOperators Classical
noncomputable section

variable {V D U K : Type} [Field K]

/-- Auxiliary. -/
abbrev Table (D U K : Type) := D → D → U → K

/-- Auxiliary. -/
abbrev Grid (V D U K : Type) := Part × V → Table D U K

/-- Paper: `lem:outer-repair`.

[Final Version, Conflict repair, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
structure Direction (V D U K : Type) [Field K] where
  flip : Equiv.Perm Part
  step : Part → Walk V D
  pull : Part → D → (U → K) ≃ₗ[K] (U → K)
  code : Part → LocalCode D K
  free : ∀ s, flip s ≠ s
  reverse : ∀ s, flip (flip s) = s
  back : ∀ s i, step (flip s) i = (step s i).symm
  undo : ∀ s i, pull (flip s) i = (pull s i).symm

namespace Direction
variable (A : Direction V D U K)

/-- Auxiliary. -/
def move (i : D) : Equiv.Perm (Part × V) :=
  Function.Involutive.toPerm (fun x => nbr A.flip A.step x.1 x.2 i) (by
    rintro ⟨s,v⟩
    simp [nbr,A.reverse,A.back])

lemma move_twice (i : D) (v : Part × V) : A.move i (A.move i v) = v := by
  simp [move,nbr,A.reverse,A.back]

/-- Auxiliary. -/
def suggest (x : Grid V D U K) (v : Part × V) (i j : D) :=
  A.pull v.1 i (x (A.move i v) i j)

/-- Auxiliary. -/
def fails (i : D) (v : Part × V) (a b : Table D U K) :=
  a i ≠ fun j => A.pull v.1 i (b i j)

lemma symmetric (i : D) (v : Part × V) (a b : Table D U K) :
    A.fails i v a b ↔ A.fails i (A.move i v) b a := by
  unfold fails
  apply not_congr
  rw [funext_iff,funext_iff (f := b i)]
  change (∀ j, a i j = A.pull v.1 i (b i j)) ↔ ∀ j, b i j = A.pull (A.flip v.1) i (a i j)
  rw [A.undo]
  exact forall_congr' fun j => by rw [LinearEquiv.eq_symm_apply,eq_comm]

end Direction

/-- Auxiliary. -/
def transpose (x : Table D U K) : Table D U K := fun i j => x j i

/-- Auxiliary. -/
def transposed (x : Grid V D U K) : Grid V D U K := fun v => transpose (x v)

/-- Paper: `lem:outer-repair`.

[Final Version, Conflict repair, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
structure Square (V D U K : Type) [Field K] where
  A : Direction V D U K
  B : Direction V D U K
  fixedA : ∀ s, A.code (B.flip s) = A.code s
  fixedB : ∀ s, B.code (A.flip s) = B.code s
  commute : ∀ i j v, B.move j (A.move i v) = A.move i (B.move j v)
  twists : ∀ s i j x, A.pull s i (B.pull (A.flip s) j x) = B.pull s j (A.pull (B.flip s) i x)

variable [Fintype D]

/-- Auxiliary. -/
def localTable (A B : LocalCode D K) (x : Table D U K) :=
  (∀ i, B.joint (x i)) ∧ ∀ j, A.joint (fun i => x i j)

/-- Auxiliary. -/
def Agreement (A B : LocalCode D K) (U : Type) (C : ℝ) :=
  ∀ F G : Table D U K, (∀ i, B.joint (F i)) → (∀ j, A.joint (transpose G j)) →
    ∃ W, localTable A B W ∧
    rowError F W + colError G W ≤ C * 𝔼 i, density {j | F i j ≠ G i j}

/-- Paper: `lem:outer-repair`.

[Final Version, Conflict repair, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem agreement_edge {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Nonempty D] {P : Walk E D} {l : ℝ} (hp : P.Contracts l) (hl : 0 ≤ l) (hb : l < 1/10000)
    {A A' : LocalCode D K} {B : LocalCode (E × D) K}
    (ha : Separated A.valid (1/16)) (ha' : Separated A'.valid (1/16))
    (hd : Separated B.valid (delta l)) :
    Agreement (LocalCode.edgeCode P A A') B U (agreementConstant (Fintype.card D) (delta l)) := by
  intro F G hf hg
  obtain ⟨W,hw,hw',he⟩ := tensor_agreement hp hl hb ha ha' hd F G hf hg
  refine ⟨W,⟨hw,hw'⟩,he.trans_eq ?_⟩
  congr 1
  unfold Discrepancy.cells Discrepancy.column density
  rw [expect_comm,expect_pair]
  apply expect_congr rfl
  intro v _
  rw [expect_comm]
  apply expect_congr rfl
  intro i _
  apply expect_congr rfl
  intro j _
  by_cases h : F (v,i) j = G (v,i) j <;> simp [hit,h]

lemma joint_map {B : LocalCode D K} {x : D → U → K} (h : B.joint x)
    (L : (U → K) ≃ₗ[K] (U → K)) : B.joint fun i => L (x i) := by
  intro u c hc
  have he : ∑ i, c i • x i = 0 := by
    funext j
    simpa [sum_apply] using h j c hc
  have e := congrArg L he
  rw [map_sum,map_zero] at e
  simpa [sum_apply] using congrFun e u

namespace Square
variable (S : Square V D U K)

/-- Auxiliary. -/
def checks : Checks (Part × V) (D ⊕ D) (Table D U K) where
  valid v := localTable (S.A.code v.1) (S.B.code v.1)
  dst := Sum.elim S.A.move S.B.move
  reverse := by rintro (i|i) v <;> exact Direction.move_twice ..
  free := by
    rintro (i|i) v he
    · exact S.A.free _ (congrArg Prod.fst he)
    · exact S.B.free _ (congrArg Prod.fst he)
  fails := Sum.elim S.A.fails (fun j v a b => S.B.fails j v (transpose a) (transpose b))
  symmetric := by rintro (i|i) v a b <;> exact Direction.symmetric ..

/-- Auxiliary. -/
def AErrors (x : Grid V D U K) (v : Part × V) := {i | x v i ≠ S.A.suggest x v i}

/-- Auxiliary. -/
def BErrors (x : Grid V D U K) (v : Part × V) :=
  {j | transpose (x v) j ≠ S.B.suggest (transposed x) v j}

/-- Auxiliary. -/
def rate (x : Grid V D U K) (v : Part × V) :=
  density (S.AErrors x v) + density (S.BErrors x v)

omit [Fintype D] in
/-- Paper: `lem:outer-repair`.

[Final Version, Conflict repair, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem opposite_edges (x : Grid V D U K) (v : Part × V) (i j : D)
    (h : S.A.suggest x v i j ≠ S.B.suggest (transposed x) v j i) :
    j ∈ S.BErrors x (S.A.move i v) ∨ i ∈ S.AErrors x (S.B.move j v) := by
  by_contra! hn
  have hb : transpose (x (S.A.move i v)) j =
      S.B.suggest (transposed x) (S.A.move i v) j := not_ne_iff.mp hn.1
  have ha : x (S.B.move j v) i = S.A.suggest x (S.B.move j v) i := not_ne_iff.mp hn.2
  apply h
  change S.A.pull v.1 i (transpose (x (S.A.move i v)) j i) =
    S.B.pull v.1 j (x (S.B.move j v) i j)
  rw [hb,ha]
  simp only [Direction.suggest,transposed,transpose,S.commute]
  exact S.twists v.1 i j _

/-- Paper: `lem:outer-repair`.

[Final Version, Conflict repair, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem around (x : Grid V D U K) (hv : ∀ v, S.checks.valid v (x v)) (v : Part × V) :
    (∀ i, (S.B.code v.1).joint (S.A.suggest x v i)) ∧
    (∀ j, (S.A.code v.1).joint (S.B.suggest (transposed x) v j)) := by
  constructor
  · intro i
    apply joint_map
    rw [← S.fixedB v.1]
    exact (hv (S.A.move i v)).1 i
  · intro j
    apply joint_map
    rw [← S.fixedA v.1]
    exact (hv (S.B.move j v)).2 j


lemma cost_fraction (x : Grid V D U K) (v : Part × V) (w : Table D U K) :
    (S.checks.localCost x v w : ℝ) / Fintype.card D =
    rowError (S.A.suggest x v) w +
      colError (transpose (S.B.suggest (transposed x) v)) w := by
  unfold Checks.localCost
  rw [Fintype.sum_sum_type,Nat.cast_add,add_div,rowError,colError,density_card,density_card]
  congr 2
  all_goals
    rw [Nat.cast_inj]
    simp only [flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply congrArg Finset.card
    apply filter_congr
    intro i _
    exact ne_comm

lemma rate_eq (x : Grid V D U K) (v : Part × V) :
    S.rate x v = (S.checks.localCost x v (x v) : ℝ) / Fintype.card D := by
  rw [cost_fraction]
  unfold rate AErrors BErrors rowError colError transpose
  simp [ne_comm]

variable [Nonempty D]

lemma discrepancy (x : Grid V D U K) (v : Part × V) :
    (𝔼 i, density {j | S.A.suggest x v i j ≠ S.B.suggest (transposed x) v j i}) ≤
      mix S.A.flip S.A.step (S.rate x) v + mix S.B.flip S.B.step (S.rate x) v := by
  let f := fun i j => hit (S.BErrors x (S.A.move i v)) j
  let g := fun j i => hit (S.AErrors x (S.B.move j v)) i
  apply le_trans (b := 𝔼 i, 𝔼 j, (f i j + g j i))
  · apply expect_le_expect
    intro i _
    apply expect_le_expect
    intro j _
    by_cases h : S.A.suggest x v i j ≠ S.B.suggest (transposed x) v j i
    · rcases S.opposite_edges x v i j h with hb|ha
      · have : f i j = 1 := Set.indicator_of_mem hb _
        rw [this,hit,Set.indicator_of_mem (show j ∈ {j | S.A.suggest x v i j ≠ S.B.suggest (transposed x) v j i} from h)]
        exact le_add_of_nonneg_right (hit_nonneg ..)
      · have : g j i = 1 := Set.indicator_of_mem ha _
        rw [this,hit,Set.indicator_of_mem (show j ∈ {j | S.A.suggest x v i j ≠ S.B.suggest (transposed x) v j i} from h)]
        exact le_add_of_nonneg_left (hit_nonneg ..)
    · rw [hit,Set.indicator_of_notMem (show j ∉ {j | S.A.suggest x v i j ≠ S.B.suggest (transposed x) v j i} from h)]
      exact add_nonneg (hit_nonneg ..) (hit_nonneg ..)
  · simp_rw [expect_add_distrib]
    rw [expect_comm (f := fun i j => g j i)]
    apply add_le_add
    · exact expect_le_expect fun i _ => le_add_of_nonneg_left (density_nonneg _)
    · exact expect_le_expect fun j _ => le_add_of_nonneg_right (density_nonneg _)

/-- Paper: `lem:outer-repair`.

[Final Version, Conflict repair, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem stable_bound {C : ℝ} (hc : 0 ≤ C)
    (ht : ∀ s, Agreement (S.A.code s) (S.B.code s) U C)
    (x : Grid V D U K) (hx : ∀ v, S.checks.valid v (x v)) (hs : S.checks.Stable x)
    (v : Part × V) :
    S.rate x v ≤ C*(mix S.A.flip S.A.step (S.rate x) v + mix S.B.flip S.B.step (S.rate x) v) := by
  obtain ⟨ha,hb⟩ := S.around x hx v
  obtain ⟨w,hw,he⟩ := ht v.1 _ (transpose (S.B.suggest (transposed x) v)) ha hb
  rw [rate_eq]
  apply le_trans (div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (hs v w hw)) (by positivity : 0 ≤ (Fintype.card D : ℝ)))
  rw [cost_fraction]
  exact he.trans (mul_le_mul_of_nonneg_left (S.discrepancy x v) hc)

end Square
end
end PcpForPpad.Outer
