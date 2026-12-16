import PcpForPpadFormalizationAndCleanup.Outer.Programs.Queries
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Testing

namespace PcpForPpad.Outer.Program
open Walk Finset
noncomputable section

/-- Each layer may use its own twist. The check is simultaneous on
the whole row of each layer.
Paper: `lem:scratch`.

[Final Version, Joint restoration, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
structure Stack (G D U : Type) (n : ℕ) where
  moves : Walk G D
  twist : Fin n → D → Equiv.Perm U
  check : Fin n → Bool → (D → U) → Prop

namespace Stack
variable {G D U Q : Type} {n : ℕ}

/-- Auxiliary. -/
abbrev Word (G D U : Type) (n : ℕ) := Packed G D (Fin n → U)

/-- Auxiliary. -/
abbrev Early (n t : ℕ) := {i : Fin n // i.val < t}

/-- Auxiliary. -/
def cut (t : ℕ) (x : Word G D U n) : Packed G D (Early n t → U) :=
  fun k s d i => x k s d i.val

variable (A : Stack G D U n)

/-- Auxiliary. -/
def axis (t : ℕ) : Axis G D (Early n t → U) where
  moves := A.moves
  twist d :=
    { toFun := fun x i => A.twist i d (x i)
      invFun := fun x i => (A.twist i d).symm (x i)
      left_inv := fun _ => funext fun _ => Equiv.symm_apply_apply _ _
      right_inv := fun _ => funext fun _ => Equiv.apply_symm_apply _ _ }
  checks b x := ∀ i, A.check i.val b (fun d => x d i)

variable [Fintype D]

/-- Paper: `lem:scratch`.

[Final Version, Joint restoration, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem separated {δ : ℝ} (hd : ∀ i b, Separated (A.check i b) δ) (t : ℕ) (b : Bool) :
    Separated ((A.axis t).checks b) δ := by
  intro x y hx hy he
  obtain ⟨d,h⟩ := Function.ne_iff.mp he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hn : (fun d => x d i) ≠ fun d => y d i := fun e => hi (congrFun e d)
  exact (hd i b _ _ (hx i) (hy i) hn).trans (density_mono fun j hj e => hj (congrFun e i))

omit [Fintype D] in
lemma local_cut (x : Word G D U n) (h : (A.axis n).Local (cut n x)) (t : ℕ) :
    (A.axis t).Local (cut t x) :=
  fun k s i => h k s ⟨i.val,i.val.isLt⟩

omit [Fintype D] in
lemma suggest_cut (x : Word G D U n) (k : G) (s : Part) (d : D) (t : ℕ) (i : Early n t) :
    (A.axis t).suggest (cut t x) k s d i =
      (A.axis n).suggest (cut n x) k s d ⟨i.val,i.val.isLt⟩ := by
  simp only [Axis.suggest,Axis.pull]
  cases front s <;> rfl

omit [Fintype D] in
lemma exact_cut (x : Word G D U n) (h : (A.axis n).Exact (cut n x)) (t : ℕ) :
    (A.axis t).Exact (cut t x) := by
  refine ⟨A.local_cut x h.1 t,fun k s => ?_⟩
  funext d i
  rw [suggest_cut,h.2]
  rfl

variable [Fintype G]

/-- Paper: `lem:scratch`.

[Final Version, Joint restoration, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem violations_cut (x : Word G D U n) (t : ℕ) :
    (A.axis t).violations (cut t x) ≤ (A.axis n).violations (cut n x) := by
  apply expect_le_expect
  intro s _
  apply expect_le_expect
  intro k _
  apply density_mono
  intro d hd he
  apply hd
  funext i
  rw [suggest_cut,he]
  rfl

/-- Auxiliary. -/
abbrev Rules (G D U Q : Type) (n : ℕ) :=
  (i : Fin n) → G → (Q → Part → D → Early n i.val → U) → Part → D → U

variable (P : Walk G Q) (R : Rules G D U Q n)

/-- Auxiliary. -/
def faults (x : Word G D U n) : Set G :=
  {k | ∃ i s d, x k s d i ≠ R i k (view P (cut i.val x) k) s d}

omit [Fintype D] in
/-- Paper: `lem:scratch`.

[Final Version, Joint restoration, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem provisional [Fintype Q] (x y : Word G D U n) (hy : faults P R y = ∅)
    (t : ℕ) :
    Axis.distance (cut (t+1) x) (cut (t+1) y) ≤ density (faults P R x) +
      (1+4*(Fintype.card Q : ℝ))*Axis.distance (cut t x) (cut t y) := by
  let S := {k | cut t x k ≠ cut t y k}
  have sub (s : Part) : Axis.error (cut (t+1) x) (cut (t+1) y) s ⊆
      (faults P R x ∪ touched P S) ∪ Axis.error (cut t x) (cut t y) s := by
    intro k hk
    by_contra hn
    simp only [Set.mem_union,not_or] at hn
    apply hk
    funext d i
    by_cases h : i.val.val < t
    · have he : cut t x k s = cut t y k s := not_ne_iff.mp hn.2
      exact congrFun (congrFun he d) ⟨i.val,h⟩
    · have he : view P (cut i.val.val x) k = view P (cut i.val.val y) k := by
        rw [show i.val.val = t from by have := i.property; omega]
        exact funext fun q => not_ne_iff.mp (fun h => hn.1.2 ⟨q,h⟩)
      have good (z : Word G D U n) (hz : k ∉ faults P R z) :
          cut (t+1) z k s d i = R i.val k (view P (cut i.val.val z) k) s d :=
        not_ne_iff.mp fun h => hz ⟨i.val,s,d,h⟩
      rw [good x hn.1.1,good y (by simp [hy]),he]
  have hi := (Axis.packing (cut t x) (cut t y)).2
  have hb : density (touched P S) ≤ Fintype.card Q * (4*Axis.distance (cut t x) (cut t y)) :=
    (touched_bound P S).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [show density (faults P R x) + (1+4*(Fintype.card Q : ℝ))*Axis.distance (cut t x) (cut t y) =
      (density (faults P R x) + Fintype.card Q * (4*Axis.distance (cut t x) (cut t y))) +
        Axis.distance (cut t x) (cut t y) by ring]
  rw [← Fintype.expect_const (ι := Part) (density (faults P R x) +
    Fintype.card Q * (4*Axis.distance (cut t x) (cut t y)))]
  unfold Axis.distance
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro s _
  exact (density_mono (sub s)).trans ((density_union _ _).trans (add_le_add_left
    ((density_union _ _).trans (add_le_add_right hb _)) _))


/-- All prefix comparisons use the same word and the same edge error budget.
Paper: `lem:scratch`.

[Final Version, Joint restoration, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem restore [Fintype Q] [Nonempty G] [Nonempty D] {l δ : ℝ}
    (hp : A.moves.Contracts l) (hl : 0 ≤ l) (hb : l ≤ δ/16) (hδ : 0 < δ)
    (hd : ∀ i b, Separated (A.check i b) δ) (x y : Word G D U n)
    (hx : (A.axis n).Local (cut n x)) (hy : (A.axis n).Exact (cut n y))
    (hr : faults P R y = ∅)
    (hs : density (faults P R x) + (1+4*(Fintype.card Q : ℝ)) *
      (2*(A.axis n).violations (cut n x)/δ) ≤ δ/16) :
    Axis.packedDistance x y ≤ 8*(A.axis n).violations (cut n x)/δ := by
  have bound (t : ℕ) : Axis.distance (cut t x) (cut t y) ≤
      2*(A.axis n).violations (cut n x)/δ := by
    refine le_trans ((A.axis t).near_bound hp hl hb hδ (A.separated hd t)
      (A.local_cut x hx t) (A.exact_cut y hy t) ?_)
      (div_le_div_of_nonneg_right (by gcongr; exact A.violations_cut x t) hδ.le)
    induction t with
    | zero =>
      have he : cut 0 x = cut 0 y := by
        funext k s d i
        exact False.elim (Nat.not_lt_zero _ i.property)
      rw [he]
      have h0 (s : Part) : Axis.error (cut 0 y) (cut 0 y) s = ∅ := by
        ext k
        simp [Axis.error]
      simp only [Axis.distance,h0,Fintype.expect_const]
      simp [density,hit]
      positivity
    | succ t ih =>
      apply (provisional P R x y hr t).trans
      refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _) hs
      exact ((A.axis t).near_bound hp hl hb hδ (A.separated hd t)
        (A.local_cut x hx t) (A.exact_cut y hy t) ih).trans
        (div_le_div_of_nonneg_right (by gcongr; exact A.violations_cut x t) hδ.le)
  calc
    _ ≤ Axis.packedDistance (cut n x) (cut n y) := by
      apply density_mono
      intro k h he
      apply h
      funext s d i
      exact congrFun (congrFun (congrFun he s) d) ⟨i,i.isLt⟩
    _ ≤ _ := (Axis.packing _ _).2.trans ((mul_le_mul_of_nonneg_left (bound n) (by norm_num : (0:ℝ) ≤ 4)).trans (by apply le_of_eq; ring))

end Stack
end
end PcpForPpad.Outer.Program
