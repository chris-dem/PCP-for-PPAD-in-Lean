import PcpForPpadFormalizationAndCleanup.Outer.Programs.Buffer

namespace PcpForPpad.Outer.Evolution
open Walk Finset Program Program.Stack
noncomputable section

variable {G D Q U X : Type} {n : ℕ} [Fintype G] [Nonempty G] [Fintype D]
  [Nonempty D] [Fintype Q] (P : Walk G Q) (A : Stack G D U n)

/-- Auxiliary. -/
abbrev Cell (D U : Type) (n : ℕ) := Part → D → Fin n → U

/-- Auxiliary. -/
def pair (x : G → X) (w : Stack.Word G D U n) : G → X × Cell D U n := fun i => (x i,w i)

/-- Auxiliary. -/
def invalid (w : Stack.Word G D U n) : Set G :=
  {k | ∃ s, ¬(A.axis n).checks (front s) (cut n w k s)}

/-- Auxiliary. -/
def edges (w : Stack.Word G D U n) : Set G :=
  {k | ∃ s, (A.axis n).suggest (cut n w) k s ≠ cut n w k s}

omit [Fintype Q] [Nonempty G] in
lemma rate (w : Stack.Word G D U n) :
    (A.axis n).violations (cut n w) ≤ density (edges A w) := by
  apply expect_le univ_nonempty
  intro s _
  apply expect_le_expect
  intro k _
  apply expect_le univ_nonempty
  intro i _
  by_cases hi : i ∈ (A.axis n).conflict (cut n w) k s
  · have he : k ∈ edges A w := ⟨s,fun h => hi (congrFun h i)⟩
    simp [hit,he,hi]
  · by_cases he : k ∈ edges A w <;> simp [hit,he,hi]

variable [Zero U]
  (test : G → (Q → X × Cell D U n) → Prop) (R : G → X)
  (rules : Rules G D U Q n) (y : Stack.Word G D U n)

/-- Auxiliary. -/
def cleaned (w : Stack.Word G D U n) : Stack.Word G D U n := by
  classical
  exact fun k => if k ∈ invalid A w then 0 else w k

omit [Fintype G] [Nonempty G] [Fintype D] [Nonempty D] [Fintype Q] in
lemma clean_local (h : ∀ i b, A.check i b 0) (w : Stack.Word G D U n) :
    (A.axis n).Local (cut n (cleaned A w)) := by
  classical
  intro k s
  by_cases hk : k ∈ invalid A w
  · intro i
    simpa [cut,cleaned,hk] using! h i.val (front s)
  · have he : cut n (cleaned A w) k = cut n w k := by
      funext a d i
      simp [cut,cleaned,hk]
    rw [he]
    exact Classical.byContradiction fun hn => hk ⟨s,hn⟩

/-- Auxiliary. -/
def expand (q : ℕ) (C : ℝ) : ℝ := 1 + q*C

/-- Auxiliary. -/
def repairCost (q : ℕ) (C δ : ℝ) := C+1 + 8*expand q (C+1)/δ

/-- Preprocess the full word once. All subsequent edge and recurrence errors
are bounded on the same cleaned word, even if the full payload is incorrect.
Paper: `lem:valid-testing`.

[Final Version, Validity testing, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem repair {δ l C : ℝ}
    (hp : A.moves.Contracts l) (hl : 0 ≤ l) (hb : l ≤ δ/16) (hδ : 0 < δ)
    (hd : ∀ i b, Separated (A.check i b) δ) (hz : ∀ i b, A.check i b 0)
    (hy : (A.axis n).Exact (cut n y)) (hr : faults P rules y = ∅)
    (check : ∀ z, edges A z ∪ faults P rules z ⊆ rejects P test (pair R z))
    (x : G → X) (w : Stack.Word G D U n)
    (hbad : invalid A w ⊆ rejects P test (pair x w)) :
    let θ := density (rejects P test (pair x w))
    let q := Fintype.card Q
    let β := expand q (C+1)*θ
    density {k | x k ≠ R k} ≤ C*θ →
    β + (1+4*q)*(2*β/δ) ≤ δ/16 →
    density {k | pair x w k ≠ pair R y k} ≤ repairCost q C δ * θ := by
  classical
  intro θ q β hx hs
  let z := cleaned A w
  have hw : density {k | pair x w k ≠ pair R z k} ≤ (C+1)*θ := by
    rw [add_mul,one_mul]
    apply le_trans _ ((density_union _ _).trans (add_le_add hx (density_mono hbad)))
    apply density_mono
    intro k hk
    by_contra hn
    simp only [Set.mem_union,not_or,Set.mem_ofPred_eq,not_ne_iff] at hn
    exact hk (by simp [pair,z,cleaned,hn.1,hn.2])
  have ht : density (edges A z ∪ faults P rules z) ≤ β := by
    apply (density_mono (check z)).trans
    apply (change_bound P test (pair x w) (pair R z)).trans
    unfold β expand
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hw (by positivity)) _
  have hv := (rate A z).trans ((density_mono Set.subset_union_left).trans ht)
  have hf : density (faults P rules z) ≤ β := (density_mono Set.subset_union_right).trans ht
  have he := restore A P rules hp hl hb hδ hd z y (clean_local A hz w) hy hr
    (le_trans (by gcongr) hs)
  have hh : Axis.packedDistance z y ≤ 8*β/δ := he.trans (by gcongr)
  unfold repairCost
  rw [add_mul,div_mul_eq_mul_div,mul_assoc 8]
  apply le_trans _ ((density_union _ _).trans (add_le_add hw hh))
  apply density_mono
  intro k hk
  by_cases hn : pair x w k = pair R z k
  · exact .inr fun he => hk (hn.trans (by simp [pair,he]))
  exact .inl hn

omit [Nonempty G] [Fintype D] [Nonempty D] [Zero U] in
/-- Simultaneous testing after repair. A failed relation on the repaired
word survives on the original input except at inverse images of changed sites.
Paper: `lem:valid-testing`.

[Final Version, Validity testing, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem recognize {V : Type} (Valid : V → Prop) (raw : V → G → X × Cell D U n)
    (x : G → X) (w : Stack.Word G D U n) {C δ γ : ℝ}
    (gap : (∃ v, Valid v ∧ pair R y = raw v) ∨ γ ≤ density (rejects P test (pair R y)))
    (close : density {k | pair x w k ≠ pair R y k} ≤
      repairCost (Fintype.card Q) C δ * density (rejects P test (pair x w)))
    (small : expand (Fintype.card Q) (repairCost (Fintype.card Q) C δ) *
      density (rejects P test (pair x w)) < γ) :
    ∃ v, Valid v ∧ density {k | pair x w k ≠ raw v k} ≤
      repairCost (Fintype.card Q) C δ * density (rejects P test (pair x w)) := by
  rcases gap with ⟨v,hv,he⟩ | he
  · exact ⟨v,hv,by rw [← he]; exact close⟩
  apply False.elim
  apply small.not_ge
  apply (he.trans (change_bound P test (pair x w) (pair R y))).trans
  unfold expand
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left close (by positivity)) _

omit [Nonempty G] in
/-- Paper: `lem:valid-testing`.

[Final Version, Validity testing, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem first_error {m : ℕ} {Y : Fin m → Type} (x y : (i : Fin m) → Y i)
    (bad : Set G) (γ : ℝ)
    (stage : ∀ i, (∀ j, j < i → x j = y j) → x i ≠ y i → γ ≤ density bad) :
    x = y ∨ γ ≤ density bad := by
  classical
  by_cases he : x = y
  · exact Or.inl he
  right
  let S := univ.filter (fun i => x i ≠ y i)
  have hn : S.Nonempty := by
    by_contra ht
    apply he
    funext i
    exact not_ne_iff.mp fun hi => ht ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  apply stage (S.min' hn) _ (mem_filter.mp (S.min'_mem hn)).2
  intro j hj
  exact not_ne_iff.mp fun h => hj.not_ge (min'_le S j (mem_filter.mpr ⟨mem_univ _,h⟩))

end
end PcpForPpad.Outer.Evolution
