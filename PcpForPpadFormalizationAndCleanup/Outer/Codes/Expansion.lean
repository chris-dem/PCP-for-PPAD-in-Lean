import PcpForPpadFormalizationAndCleanup.Outer.Codes.Group
import PcpForPpadFormalizationAndCleanup.Complexity.Primitives
import PcpForPpadFormalizationAndCleanup.Expanders.Spectral

namespace PcpForPpad.Outer
open Matrix MatrixGroups Finset Walk
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {G S D : Type} [Group G] [Group S]

/-- Auxiliary. -/
def cayley (a : D → G) : Walk G D := fun i => Equiv.mulRight (a i)

/-- Auxiliary. -/
def extra (t : G) : Bool → G := fun b => if b then t else 1

/-- Auxiliary. -/
def liftLabels (φ : S →* G) (a : D → S) (t : G) (i : D × Bool) :=
  φ (a i.1) * extra t i.2

variable [Fintype S] [Fintype G] [Fintype D]

/-- Pull back each translate to the source group. Averaging over all translates
removes the multiplicity of the kernel without choosing coset representatives.
Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem lift_contracts (φ : S →* G) (a : D → S) (t : G) {l : ℝ} (hl : 0 ≤ l)
    (h : (cayley a).Contracts l)
    (cover : ∀ g, ∃ s, g = φ s ∨ g = φ s * t) (sq : ∃ s, t*t = φ s) :
    (cayley (liftLabels φ a t)).Contracts l := by
  intro f hf
  let F := (cayley (extra t)).avg f
  have reindex (x y : G) (s : S) :
      (𝔼 u, f (x * φ u * φ s * y)) = 𝔼 u, f (x * φ u * y) :=
    Fintype.expect_equiv (Equiv.mulRight s) _ _ (by intro u; simp [mul_assoc])
  obtain ⟨v,hv⟩ := sq
  have pair (x : G) : F x = (f (x*t) + f x)/2 := by
    unfold F avg
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    simp [cayley,extra]
  have centered (x : G) : (𝔼 s, F (x * φ s)) = 0 := by
    have swap (y : G) : (𝔼 s, F (x * φ s * y)) = (𝔼 s, F (x * φ s)) := by
      obtain ⟨w,rfl|rfl⟩ := cover y
      · exact Fintype.expect_equiv (Equiv.mulRight w) _ _ (by intro u; simp [mul_assoc])
      · simp only [pair, ← expect_div,expect_add_distrib, ← mul_assoc _ (φ w) t, mul_assoc (x * φ _ * φ w),hv]
        rw [reindex x _ w,reindex x _ w]
        have e : (𝔼 u, f (x * φ u * φ v)) = 𝔼 u, f (x * φ u) := by
          simpa using reindex x 1 v
        rw [e,add_comm]
    calc
      _ = 𝔼 y, 𝔼 s, F (x * φ s * y) := by simp_rw [swap]; simp
      _ = 𝔼 s, 𝔼 y, F (x * φ s * y) := expect_comm ..
      _ = 𝔼 _ : S, 𝔼 y, F y := expect_congr rfl fun s _ =>
        Fintype.expect_equiv (Equiv.mulLeft (x * φ s)) _ F fun _ => rfl
      _ = 0 := by rw [Fintype.expect_const, show (𝔼 y, F y) = 0 from
        ((cayley (extra t)).stationary f).trans hf]
  let P := cayley (liftLabels φ a t)
  have step (x : G) : (cayley a).avg (fun s => F (x * φ s)) = fun s => P.avg f (x * φ s) := by
    funext s
    unfold P F avg
    rw [expect_pair]
    simp [cayley,liftLabels,mul_assoc]
  have bound (x : G) : (∑ s, (P.avg f (x * φ s))^2) ≤ l^2 * ∑ s, F (x * φ s)^2 := by
    have b := pow_le_pow_left₀ (norm_nonneg _) (h _ (centered x)) 2
    rw [step, mul_pow, Walk.norm_sq, Walk.norm_sq] at b
    exact b
  have total (g : G → ℝ) :
      (∑ x, ∑ s, g (x * φ s)^2) = Fintype.card S * ‖Walk.vec g‖ ^ 2 := by
    rw [sum_comm, Walk.norm_sq]
    simp [show ∀ s, (∑ x, g (x * φ s)^2) = ∑ x, g x^2 from
      fun s => Equiv.sum_comp (Equiv.mulRight (φ s)) (fun y => g y^2)]
  have b := sum_le_sum (s := univ) (fun x _ => bound x)
  rw [← Finset.mul_sum, total, total, mul_left_comm] at b
  apply le_trans (b := l * ‖Walk.vec F‖) _ (mul_le_mul_of_nonneg_left
    ((cayley (extra t)).nonexpansive f) hl)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact le_of_mul_le_mul_left b (by positivity : 0 < (Fintype.card S : ℝ))

variable (p : ℕ) [Fact p.Prime]

/-- Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem determinant_cover :
    let φ := Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod p)
    ∃ t : Factor p, (∀ g, ∃ s, g = φ s ∨ g = φ s * t) ∧ ∃ s, t*t = φ s := by
  let φ := Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod p)
  obtain ⟨d,hd⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  obtain ⟨T,hT⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) d
  have liftSq (A : GL (Fin 2) (ZMod p)) (u : (ZMod p)ˣ) (hu : A.det = u^2) :
      ∃ s, ProjGenLinGroup.mk A = φ s := by
    have ha : A * GeneralLinearGroup.scalar _ u⁻¹ ∈
        (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod p)).range := by
      rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det,MonoidHom.mem_ker]
      simp [hu, GeneralLinearGroup.det_scalar]
    obtain ⟨s,hs⟩ := ha
    exact ⟨s,ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨u⁻¹,hs.symm⟩⟩
  refine ⟨ProjGenLinGroup.mk T, fun g => ?_, ?_⟩
  · obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective g
    obtain ⟨n,hn⟩ := hd A.det
    change d^n = A.det at hn
    obtain ⟨k,hk|hk⟩ := Nat.even_or_odd' n
    · obtain ⟨s,hs⟩ := liftSq A (d^k) (by rw [← hn,hk,mul_comm,pow_mul])
      exact ⟨s,Or.inl hs⟩
    · obtain ⟨s,hs⟩ := liftSq (A*T⁻¹) (d^k) (by
        rw [map_mul,map_inv,hT,← hn,hk,pow_succ,mul_inv_cancel_right,mul_comm,pow_mul])
      rw [map_mul,map_inv] at hs
      exact ⟨s,Or.inr (mul_inv_eq_iff_eq_mul.mp hs)⟩
  · rw [← map_mul]
    exact liftSq _ d (by rw [map_mul,hT,pow_two])

/-- Auxiliary. -/
def elementary : Fin 4 → SL(2, ZMod p) :=
  ![slUpper _,(slUpper _)⁻¹,slLower _,(slLower _)⁻¹]

/-- Auxiliary. -/
def lazySL (i : Bool × Fin 4) := if i.1 then elementary p i.2 else 1

/-- Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem elementary_expansion (hbg : BGElementaryGap) :
    ∃ l : ℝ, 0 ≤ l ∧ l < 1 ∧ ∀ (q : ℕ) [Fact q.Prime], (cayley (lazySL q)).Contracts l := by
  obtain ⟨c,hc,gap⟩ := hbg
  let b := max 0 (1-c)
  have hb : 0 ≤ b := le_max_left _ _
  have hb' : b < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨(1+b)/2,by positivity,by linarith,fun q _ => ?_⟩
  have he : cayley (lazySL q) = (cayley (elementary q)).half := by
    funext ⟨i,j⟩
    cases i <;> ext x <;> simp [cayley,lazySL,half]
  rw [he]
  apply half_contracts _ _ (by linarith)
  · intro f hf
    have hz : (∑ x, f x) = 0 := by rw [← Fintype.card_mul_expect,hf,mul_zero]
    rw [Walk.dot,Walk.norm_sq]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 0 (1-c))
      (sum_nonneg fun _ _ => sq_nonneg _))
    simpa [avg,cayley,elementary,Fintype.expect_eq_sum_div_card,Fin.sum_univ_four,
      mul_comm] using gap q f hz
  · let r : Fin 4 → Fin 4 := ![1,0,3,2]
    apply Walk.symmetric _ (Function.Involutive.toPerm r (by intro i; fin_cases i <;> rfl))
    intro i
    change Equiv.mulRight (elementary q (r i)) = (Equiv.mulRight _).symm
    rw [Equiv.mulRight_symm]
    fin_cases i <;> simp [elementary,r]

/-- Auxiliary. -/
instance factorFintype : Fintype (Factor p) :=
  letI : Finite (Factor p) := Finite.of_surjective _ ProjGenLinGroup.mk_surjective
  Fintype.ofFinite _

section
variable [DecidableEq G] (φ : S →* G)

/-- Auxiliary. -/
def coverTest (t : G) : Cslib.Algorithms.Lean.TimeM ℕ Bool :=
  ⟨decide ((∀ g, ∃ s, g = φ s ∨ g = φ s * t) ∧ ∃ s, t*t = φ s),
    8 * (Fintype.card G + 1) * (Fintype.card S + 1)⟩

omit [Fintype D] in
/-- Paper: `lem:expansion`. -/
theorem find_cover {m : ℕ} (e : Fin m ≃ G)
    (h : ∃ t, (∀ g, ∃ s, g = φ s ∨ g = φ s * t) ∧ ∃ s, t*t = φ s) :
    let run := Charged.search (coverTest φ) (List.ofFn e)
    run.time ≤ m * (8 * (Fintype.card G + 1) * (Fintype.card S + 1) + 1) ∧
    ∃ t, run.ret = some t ∧ (∀ g, ∃ s, g = φ s ∨ g = φ s * t) ∧ ∃ s, t*t = φ s := by
  obtain ⟨ht,hn,hs⟩ := Charged.search_spec (test := coverTest φ) (List.ofFn e)
    (B := 8 * (Fintype.card G + 1) * (Fintype.card S + 1)) (fun _ _ => le_rfl)
  rw [List.length_ofFn] at ht
  refine ⟨ht,?_⟩
  cases eq : (Charged.search (coverTest φ) (List.ofFn e)).ret with
  | none =>
    obtain ⟨t,hh⟩ := h
    exact False.elim (hn.mp eq t (List.mem_ofFn.mpr (e.surjective t)) (decide_eq_true hh))
  | some t => exact ⟨t,rfl,of_decide_eq_true (hs t eq).2⟩

end

/-- Auxiliary. -/
abbrev FactorLabel := (Bool × Fin 4) × Bool

/-- Auxiliary. -/
def factorLabels (t : Factor p) : FactorLabel → Factor p :=
  liftLabels Matrix.SpecialLinearGroup.toPGL (lazySL p) t

/-- Auxiliary. -/
def productLabels {U B : Type} [Group U] (a : D → G) (b : B → U)
    (i : Bool × D × B) : G × U := if i.1 then (a i.2.1,1) else (1,b i.2.2)

omit [Fintype G] [Fintype D] in
lemma product_eq {U B : Type} [Group U] (a : D → G) (b : B → U) :
    cayley (productLabels a b) = (cayley a).product (cayley b) := by
  funext ⟨i,j,k⟩
  apply Equiv.ext
  rintro ⟨g,u⟩
  cases i <;> simp [productLabels,cayley,Walk.product,rows]

/-- Auxiliary. -/
abbrev HLabel := Bool × FactorLabel × Bool × FactorLabel × FactorLabel

/-- Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem projective_gap (hbg : BGElementaryGap) :
    ∃ l : ℝ, 0 ≤ l ∧ l < 1 ∧ ∀ {r} (G : IndexGroup r),
      ∃ a : HLabel → G.H, (cayley a).Contracts l := by
  obtain ⟨l,hl,hlt,h⟩ := elementary_expansion hbg
  have factor (q : ℕ) [Fact q.Prime] :
      ∃ a : FactorLabel → Factor q, (cayley a).Contracts l := by
    classical
    obtain ⟨_,t,_,cover,sq⟩ := find_cover Matrix.SpecialLinearGroup.toPGL
      (Fintype.equivFin (Factor q)).symm (determinant_cover q)
    exact ⟨factorLabels q t, lift_contracts _ _ _ hl (h q) cover sq⟩
  refine ⟨(1+(1+l)/2)/2,by positivity,by linarith,fun {r} G => ?_⟩
  obtain ⟨a,ha⟩ := factor G.a
  obtain ⟨b,hb⟩ := factor G.b
  obtain ⟨c,hc⟩ := factor G.c
  refine ⟨productLabels a (productLabels b c), ?_⟩
  rw [product_eq,product_eq]
  have bc := product_contracts _ _ hb hc hl hl
  rw [max_self] at bc
  exact (product_contracts _ _ ha bc hl (by positivity)).mono
    (by rw [max_eq_right (by linarith : l ≤ (1+l)/2)])

/-- Auxiliary. -/
def words (a : D → G) (n : ℕ) (u : Fin n → D) := (cayley a).power n u 1

omit [Fintype G] [Fintype D] in
lemma words_eq (a : D → G) (n : ℕ) : cayley (words a n) = (cayley a).power n := by
  suffices ∀ (u : Fin n → D) (x : G), x * (cayley a).power n u 1 =
      (cayley a).power n u x from funext fun u => Equiv.ext (this u)
  induction n with
  | zero => simp [power]
  | succ n ih =>
    intro u x
    simp only [power,Equiv.trans_apply]
    rw [← ih _ (cayley a _ 1),← ih _ (cayley a _ x)]
    simp [cayley,mul_assoc]

/-- Pair a word with an independently reversed word. Swapping the two
indices inverts the label, even with repetitions.
Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem symmetric_power [Nonempty D] (a : D → G) {l : ℝ} (hl : 0 ≤ l)
    (h : (cayley a).Contracts l) (n : ℕ) :
    ∃ b : (Fin n → D) × (Fin n → D) → G,
      (∀ i, b i.swap = (b i)⁻¹) ∧ (cayley b).Contracts (l^n) := by
  let w := words a n
  let b := fun i : (Fin n → D) × (Fin n → D) => w i.1 * (w i.2)⁻¹
  refine ⟨b,by simp [b],fun f hf => ?_⟩
  have he : (cayley b).avg f = (cayley w).avg ((cayley w).back.avg f) := by
    funext x
    unfold avg
    rw [expect_pair]
    simp [b,cayley,back,mul_assoc]
  have hw : (cayley w).Contracts (l^n) := by rw [show w = words a n from rfl,words_eq]; exact h.power hl _
  rw [he]
  exact (hw _ (((cayley w).back.stationary _).trans hf)).trans
    (mul_le_mul_of_nonneg_left ((cayley w).back.nonexpansive _) (by positivity))

end
end PcpForPpad.Outer
