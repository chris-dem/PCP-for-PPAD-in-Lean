import PcpForPpadFormalizationAndCleanup.Outer.Codes.Confinement
import PcpForPpadFormalizationAndCleanup.Outer.Codes.EdgeCode

namespace PcpForPpad.Outer
open Walk Finset Discrepancy LocalCode
open scoped BigOperators
noncomputable section

variable {V D U J K : Type} [Fintype V] [Fintype D] [Fintype J] [Field K]
  [Nonempty V] [Nonempty D] [Nonempty J]

omit [Fintype V] [Nonempty V] [Nonempty D] [Nonempty J] in
lemma union_rows {X : J → Prop} (E : D → J → Prop) (h : ∀ j, X j → ∃ i, E i j) :
    density {j | X j} ≤ ∑ i, density {j | E i j} := by
  unfold density
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro j _
  by_cases hj : X j
  · obtain ⟨i,hi⟩ := h j hj
    exact le_trans (b := hit {k | E i k} j) (by simp [hit,hj,hi])
      (single_le_sum (f := fun i => hit {k | E i k} j) (fun _ _ => hit_nonneg ..) (mem_univ i))
  · simp only [hit, Set.indicator_of_notMem (show j ∉ {j | X j} from hj)]
    exact sum_nonneg fun _ _ => hit_nonneg ..

omit [Fintype V] [Nonempty V] [Nonempty D] [Nonempty J] in
/-- Each failed check is a whole nonzero row of syndromes.
Paper: `lem:outer-tensor`.

[Final Version, Tensor agreement, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem clean_stars {A : LocalCode D K} {B : LocalCode J K} {δ d : ℝ}
    (ha : Separated A.valid d) (hb : Separated B.valid δ)
    (F G : V → D → J → U → K) (hf : ∀ v i, B.joint (F v i))
    (hg : ∀ v j, A.joint fun i => G v i j) :
    clean (fun v i j => F v i j ≠ G v i j) δ d := by
  intro v hv j hj
  apply joint_distance ha _ _ _ (hg v j) (fun he => hj.elim fun i hi => hi (congrFun he i))
  intro u c hc
  let z := fun a => ∑ i, c i * F v i a u
  have hz : B.valid z := by
    intro b hb'
    unfold z
    simp_rw [Finset.mul_sum,mul_left_comm (b _) (c _)]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by rw [← Finset.mul_sum,hf v i u b hb',mul_zero]
  by_contra hne
  have low := hb z 0 hz (by intro a _; simp) (fun e => hne (congrFun e j))
  apply hv
  apply low.trans
  apply union_rows
  intro a ha'
  by_contra! h
  apply ha'
  change z a = 0
  unfold z
  simp_rw [h]
  exact hg v a u c hc

omit [Nonempty J] in
lemma bounded_density (S : Set J) [Nonempty J] : density S ≤ 1 := by
  apply expect_le univ_nonempty
  intro i _
  simp [hit,Set.indicator]
  split <;> norm_num

/-- Auxiliary. -/
def agreementConstant (d₀ : ℕ) (δ : ℝ) :=
  2 * ((d₀:ℝ)/δ + 4096) * (512 + 2/δ)

lemma cutoffs {d₀ : ℕ} {δ z : ℝ} (hd : 0 < δ) (hz : 0 ≤ z)
    (hs : agreementConstant d₀ δ * z < 2) :
    d₀*z/δ < (1/16)/32 ∧ 2*(d₀*z/δ) < δ ∧ 4096*z < δ ∧
    2*(d₀*z/δ) + 4096*z ≤ agreementConstant d₀ δ * z := by
  let w := (d₀:ℝ)*z/δ + 4096*z
  have hw : 0 ≤ w := by unfold w; positivity
  have he : agreementConstant d₀ δ * z = 2*w*(512 + 2/δ) := by
    unfold agreementConstant w; ring
  have hw' : 0 ≤ w/δ := by positivity
  rw [he,show 2*w*(512+2/δ) = 1024*w + 4*(w/δ) by ring] at hs ⊢
  have h1 : w < 1/512 := by linarith
  have h2 : 2*w < δ := by
    rw [← div_lt_one hd, mul_div_assoc]
    linarith
  have h0 : 0 ≤ (d₀:ℝ)*z/δ := by positivity
  unfold w at *
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  linarith

/-- Auxiliary. -/
def rowError {A : Type} [Fintype A] (F W : A → J → U → K) := density {i | F i ≠ W i}

/-- Auxiliary. -/
def colError {A : Type} (G W : A → J → U → K) :=
  density {j | (fun i => G i j) ≠ (fun i => W i j)}

/-- Paper: `lem:outer-tensor`.

[Final Version, Tensor agreement, p. 26](../../../paper/PCP-for-PPAD-final.pdf#page=26) -/
theorem tensor_agreement [DecidableEq V] {P : Walk V D} {l : ℝ}
    (hp : P.Contracts l) (hl : 0 ≤ l) (hb : l < 1/10000)
    {A A' : LocalCode D K} {B : LocalCode J K}
    (ha : Separated A.valid (1/16)) (ha' : Separated A'.valid (1/16))
    (hd : Separated B.valid (delta l))
    (F G : V × D → J → U → K) (hf : ∀ i, B.joint (F i))
    (hg : ∀ j, (edgeCode P A A').joint fun i => G i j) :
    ∃ W : V × D → J → U → K, (∀ i, B.joint (W i)) ∧
      (∀ j, (edgeCode P A A').joint fun i => W i j) ∧
      rowError F W + colError G W ≤ agreementConstant (Fintype.card D) (delta l) *
        cells (fun v i j => F (v,i) j ≠ G (v,i) j) := by
  classical
  let X := fun v i j => F (v,i) j ≠ G (v,i) j
  let δ := delta l
  let z := cells X
  have hδ : 0 < δ := by unfold δ delta; linarith
  have hz : 0 ≤ z := expect_nonneg fun _ _ => expect_nonneg fun _ _ => density_nonneg _
  by_cases hs : agreementConstant (Fintype.card D) δ * z < 2
  swap
  · refine ⟨0,fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,?_⟩
    exact (add_le_add (bounded_density _) (bounded_density _)).trans
      (by rw [one_add_one_eq_two]; exact le_of_not_gt hs)
  obtain ⟨h1,h2,h3,h4⟩ := cutoffs hδ hz hs
  have starG (j) := (edge_joint P A A' _).mp (hg j)
  have left : clean X δ (1/16) := clean_stars ha hd
    (fun v i => F (v,i)) (fun v i => G (v,i)) (fun _ _ => hf _) (fun v j => (starG j).1 v)
  have right : clean (reverse X P) δ (1/16) := clean_stars ha' hd
    (fun v i => F ((P i).symm v,i)) (fun v i => G ((P i).symm v,i))
    (fun _ _ => hf _) (fun v j => (starG j).2 v)
  let T := univ.filter fun j => column X j < (1/16)^2/16
  have good := (confined X δ hp hl (by norm_num) (by linarith) hδ left right h1 T
    (fun _ h => (mem_filter.mp h).2)).1
  let L : Set (V × D) := {i | i.1 ∈ active X T}
  have hL : density L ≤ 2*(Fintype.card D*z/δ) := by
    apply le_trans _ good
    unfold density
    rw [expect_pair]
    exact le_of_eq (expect_congr rfl fun v _ => Fintype.expect_const (hit (active X T) v))
  have hT : density (T : Set J)ᶜ ≤ 4096*z := by
    have e : (T : Set J)ᶜ = {j | (1/16)^2/16 ≤ column X j} := by ext; simp [T]
    rw [e]
    apply (tail_count (column X) (fun _ => expect_nonneg fun _ _ => density_nonneg _)
      (by norm_num : (0:ℝ) < (1/16)^2/16)).trans_eq
    unfold z cells
    ring
  obtain ⟨Q,hQ,hQ'⟩ := lift_rows (U := U) B hd T (hT.trans_lt h3)
  let W := fun i => Q (G i)
  have rows (i) (hi : i ∉ L) : W i = F i := by
    apply hQ' _ _ (hf i)
    intro j hj
    exact Eq.symm (not_ne_iff.mp fun hn => hi ⟨i.2,j,hj,hn⟩)
  have cols (j) : (edgeCode P A A').joint (fun i => W i j) := preserve _ G hg Q j
  refine ⟨W,fun _ => hQ _,cols,?_⟩
  apply le_trans (add_le_add (le_trans _ hL) (le_trans _ hT)) h4
  · exact density_mono fun i he => by by_contra hi; exact he (rows i hi).symm
  · apply density_mono
    intro j hj hmem
    apply hj
    apply puncture (joint_distance (edge_distance P A A' hp hl ha ha'))
      (T := Lᶜ) (by rw [compl_compl]; exact hL.trans_lt h2) (hg j) (cols j)
    intro i hi
    change G i j = W i j
    rw [rows i hi]
    exact Eq.symm (not_ne_iff.mp fun hn => hi ⟨i.2,j,hmem,hn⟩)

end
end PcpForPpad.Outer
