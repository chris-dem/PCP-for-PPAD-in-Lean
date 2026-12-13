import PcpForPpadFormalizationAndCleanup.Expanders.Averaging
import PcpForPpadFormalizationAndCleanup.Soundness.Concrete

namespace PcpForPpad
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace Walk
variable {V D U B : Type} [Fintype V] [Fintype D] [Fintype U] [Fintype B]
variable (P : Walk V D) {l : ℝ}

/-- Auxiliary. -/
def centeredSpace (V : Type) [Fintype V] : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {f | (𝔼 x, f x) = 0}
  add_mem' {x y} hx hy := by
    change (𝔼 i, (x i + y i)) = 0
    rw [expect_add_distrib, show (𝔼 i, x i) = 0 from hx, show (𝔼 i, y i) = 0 from hy, add_zero]
  zero_mem' := by change (𝔼 _ : V, (0 : ℝ)) = 0; simp
  smul_mem' r f hf := by
    change (𝔼 i, r * f i) = 0
    rw [← mul_expect, show (𝔼 i, f i) = 0 from hf, mul_zero]

/-- Auxiliary. A word acts from its first letter to its last. -/
def power : (n : ℕ) → Walk V (Fin n → D)
  | 0, _ => Equiv.refl _
  | n+1, w => (P (w 0)).trans (power n (Fin.tail w))

/-- Auxiliary. -/
def half : Walk V (Bool × D) := fun p => if p.1 then P p.2 else Equiv.refl _

/-- Auxiliary. -/
def copies (B : Type) : Walk V (D × B) := fun p => P p.1

omit [Fintype V] in
lemma copies_avg [Nonempty B] (f : V → ℝ) : (P.copies B).avg f = P.avg f := by
  ext x
  unfold avg
  rw [expect_pair]
  simp [copies]

lemma power_card (n : ℕ) : Fintype.card (Fin n → D) = Fintype.card D ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]

omit [Fintype V] in
lemma power_zero (f : V → ℝ) : (P.power 0).avg f = f := by
  ext; simp [avg, power]

omit [Fintype V] in
lemma power_succ (n : ℕ) (f : V → ℝ) :
    (P.power (n+1)).avg f = P.avg ((P.power n).avg f) := by
  ext x
  let e := Fin.consEquiv (fun _ : Fin (n+1) => D)
  unfold avg
  rw [← Fintype.expect_equiv e (fun p => f (P.power (n+1) (e p) x)) _ (fun _ => rfl)]
  rw [expect_pair]
  simp [e, power, Fin.consEquiv]

omit [Fintype V] in
/-- The executable label word and the operator power agree.
Paper: `lem:spectrum`.

[Final Version, Powers and laziness, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem power_op (n : ℕ) : (P.power n).op = P.op ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LinearMap.ext fun f => congrArg vec (P.power_zero f)
  | succ n ih =>
    rw [pow_succ', ← ih]
    exact LinearMap.ext fun f => congrArg vec (P.power_succ n f)

variable [Nonempty D]

/-- Use the Rayleigh formula on the invariant subspace, even if it is zero.
Paper: `lem:spectrum`.

[Final Version, Powers and laziness, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem contracts_iff_radius (hs : P.op.IsSymmetric) (hl : 0 ≤ l) :
    P.Contracts l ↔ ∀ f : V → ℝ, (𝔼 x, f x) = 0 →
      |⟪vec (P.avg f), vec f⟫| ≤ l * ‖vec f‖ ^ 2 := by
  constructor
  · intro h f hf
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (h f hf) (norm_nonneg _)).trans_eq (by ring))
  intro h
  let K := centeredSpace V
  have inv : ∀ f ∈ K, P.op f ∈ K := fun f hf => (P.stationary f).trans hf
  let T := (P.op.restrict inv).toContinuousLinearMap
  have hT : T.toLinearMap.IsSymmetric := fun f g => hs f g
  have hnorm : ‖T‖ ≤ l := by
    rw [T.norm_eq_iSup_rayleighQuotient hT]
    refine ciSup_le fun f => ?_
    change |⟪T f,f⟫ / ‖f‖ ^ 2| ≤ l
    by_cases hf : f = 0
    · simpa [hf] using hl
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖f‖), div_le_iff₀ (by positivity)]
    exact h f.val f.property
  intro f hf
  exact T.le_of_opNorm_le hnorm (⟨vec f,hf⟩ : K)

/-- The expected squared displacement of the original labels is four
times the half-lazy Dirichlet form.
Paper: `lem:spectrum`.

[Final Version, Powers and laziness, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem displacement (f : V → ℝ) :
    (𝔼 d, ‖vec (f ∘ P d) - vec f‖ ^ 2) =
      2 * (‖vec f‖ ^ 2 - ⟪vec (P.avg f), vec f⟫) := by
  simp only [norm_sub_sq_real, norm_reindex, expect_add_distrib, expect_sub_distrib,
    Fintype.expect_const, ← mul_expect, dot, expect_sum_comm, ← expect_mul, Function.comp_apply]
  unfold avg
  ring

omit [Fintype V] in
lemma half_avg (f : V → ℝ) (x : V) :
    P.half.avg f x = (P.avg f x + f x) / 2 := by
  unfold avg
  rw [expect_pair, Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  simp [half]

omit [Fintype V] in
lemma half_op (f : V → ℝ) :
    vec (P.half.avg f) = (2 : ℝ)⁻¹ • (vec (P.avg f) + vec f) := by
  ext x; simp [vec, half_avg]; ring

/-- The lower estimate holds on the entire space.
Paper: `lem:spectrum`.

[Final Version, Powers and laziness, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem half_nonneg (f : V → ℝ) : 0 ≤ ⟪vec (P.half.avg f), vec f⟫ := by
  rw [half_op, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq]
  have h := (abs_real_inner_le_norm (vec (P.avg f)) (vec f)).trans
    (mul_le_mul_of_nonneg_right (P.nonexpansive f) (norm_nonneg _))
  linarith [(abs_le.mp h).1]

lemma half_symmetric (hs : P.op.IsSymmetric) : P.half.op.IsSymmetric := by
  intro f g
  change ⟪vec (P.half.avg f),g⟫ = ⟪f,vec (P.half.avg g)⟫
  rw [half_op, half_op, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right]
  change (2:ℝ)⁻¹ * (⟪P.op f,g⟫ + ⟪f,g⟫) = (2:ℝ)⁻¹ * (⟪f,P.op g⟫ + ⟪f,g⟫)
  rw [hs f g]

/-- Only an upper form bound on the original symmetric walk is needed.
Paper: `lem:spectrum`.

[Final Version, Powers and laziness, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem half_contracts (hs : P.op.IsSymmetric) (hl : -1 ≤ l)
    (h : ∀ f : V → ℝ, (𝔼 x, f x) = 0 →
      ⟪vec (P.avg f), vec f⟫ ≤ l * ‖vec f‖ ^ 2) :
    P.half.Contracts ((1+l)/2) := by
  apply (P.half.contracts_iff_radius (P.half_symmetric hs) (by linarith)).mpr
  intro f hf
  rw [abs_of_nonneg (P.half_nonneg f), half_op, real_inner_smul_left,
    inner_add_left, real_inner_self_eq_norm_sq]
  linarith [h f hf]

variable {P}

/-- Paper: `lem:spectrum`.

[Final Version, Powers and laziness, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem Contracts.back (h : P.Contracts l) : P.back.Contracts l := by
  intro f hf
  let g := P.back.avg f
  have hg := (P.back.stationary f).trans hf
  by_cases hz : vec g = 0
  · have := (norm_nonneg (vec (P.avg f))).trans (h f hf)
    simpa [show P.back.avg f = g from rfl, hz] using this
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  change ‖vec g‖ * ‖vec g‖ ≤ _
  rw [← sq, ← real_inner_self_eq_norm_sq]
  have he : ⟪vec (P.avg g), vec f⟫ = ⟪vec g,vec g⟫ := P.dual g f
  rw [← he]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    ((mul_le_mul_of_nonneg_right (h g hg) (norm_nonneg _)).trans_eq (by ring))

/-- Paper: `lem:spectrum`.

[Final Version, Powers and laziness, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem Contracts.power (h : P.Contracts l) (hl : 0 ≤ l) (n : ℕ) :
    (P.power n).Contracts (l^n) := by
  intro f hf
  induction n with
  | zero => simp [power_zero]
  | succ n ih =>
    rw [power_succ, pow_succ', mul_assoc]
    exact (h _ (((P.power n).stationary f).trans hf)).trans (mul_le_mul_of_nonneg_left ih hl)

/-- Paper: `lem:spectrum`.

[Final Version, Powers and laziness, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem power_length (hl : 0 ≤ l) (hl' : l < 1)
    {t : ℝ} (ht : 0 < t) : ∃ n : ℕ, 0 < n ∧ l^n < t := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ht hl'
  exact ⟨n+1, Nat.succ_pos _,
    (pow_le_pow_of_le_one hl hl'.le (Nat.le_succ n)).trans_lt hn⟩

/-- Auxiliary. Keep both label draws, so the two factors have equal weight
even if their degrees differ. -/
def product (P : Walk V D) (Q : Walk U B) : Walk (V × U) (Bool × D × B) :=
  fun p => if p.1 then Equiv.prodCongr (P p.2.1) (Equiv.refl U) else Q.rows V p.2.2

variable [Nonempty B] [Nonempty U] (P) (Q : Walk U B)

omit [Fintype V] [Fintype U] [Nonempty U] in
lemma product_avg (f : V × U → ℝ) (x : V × U) :
    (P.product Q).avg f x =
      ((𝔼 d, f (P d x.1,x.2)) + (𝔼 b, f (x.1,Q b x.2))) / 2 := by
  unfold avg
  rw [expect_pair, Fintype.expect_eq_sum_div_card, Fintype.sum_bool, expect_pair, expect_pair]
  rcases x with ⟨x,y⟩
  simp [product, rows]

omit [Nonempty U] in
lemma product_bound (f : V × U → ℝ) {a b : ℝ}
    (h₁ : ‖vec (fun x : V × U => 𝔼 d, f (P d x.1,x.2))‖ ≤ a * ‖vec f‖)
    (h₂ : ‖vec ((Q.rows V).avg f)‖ ≤ b * ‖vec f‖) :
    ‖vec ((P.product Q).avg f)‖ ≤ (a+b)/2 * ‖vec f‖ := by
  let L := vec (fun x : V × U => 𝔼 d, f (P d x.1,x.2))
  let R := vec ((Q.rows V).avg f)
  have he : vec ((P.product Q).avg f) = (2:ℝ)⁻¹ • (L + R) := by
    ext x
    change (P.product Q).avg f x = (2:ℝ)⁻¹ *
      ((𝔼 d, f (P d x.1,x.2)) + (𝔼 b, f (x.1,Q b x.2)))
    rw [product_avg]; ring
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  change ‖L‖ ≤ _ at h₁
  change ‖R‖ ≤ _ at h₂
  linarith [norm_add_le L R]

omit [Fintype V] [Nonempty U] in
lemma row_mean (f : V × U → ℝ) (x : V) :
    (𝔼 y, (P.product Q).avg f (x,y)) = P.half.avg (fun i => 𝔼 j, f (i,j)) x := by
  simp only [product_avg, ← expect_div, expect_add_distrib, half_avg]
  rw [expect_comm]
  exact congrArg (fun z => (P.avg (fun i => 𝔼 j, f (i,j)) x + z)/2)
    (Q.stationary (fun y => f (x,y)))

/-- The projections onto row means and deviations commute with the
product. On each component at least one of the two steps contracts.
Paper: `lem:product`.

[Final Version, Product expansion, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem product_contracts {r : ℝ} (hp : P.Contracts l) (hq : Q.Contracts r)
    (hl : 0 ≤ l) (hr : 0 ≤ r) :
    (P.product Q).Contracts ((1 + max l r)/2) := by
  intro f hf
  let m := fun x => 𝔼 y, f (x,y)
  let c : V × U → ℝ := fun x => m x.1
  let z := f - c
  let T := P.product Q
  have hm : (𝔼 i, m i) = 0 := (expect_pair f).symm.trans hf
  have hz (x : V) : (𝔼 y, z (x,y)) = 0 := by
    simp [z, c, m, expect_sub_distrib]
  have proj (g : V × U → ℝ) :
      ‖vec g‖ ^ 2 = ‖replicaMean (vec g)‖ ^ 2 + ‖vec g - replicaMean (vec g)‖ ^ 2 := by
    have e := (replicaConst V U).norm_sq_eq_add_norm_sq_starProjection (vec g)
    rw [Submodule.starProjection_orthogonal_val, starProjection_replicaConst] at e
    exact e
  have ec : replicaMean (vec f) = vec c := by
    ext; simp [replicaMean, c, m, Fintype.expect_eq_sum_div_card]
  have etc : replicaMean (vec (T.avg f)) = vec (T.avg c) := by
    ext ⟨x,y⟩
    change (∑ j, T.avg f (x,j)) / (Fintype.card U : ℝ) = T.avg c (x,y)
    rw [← Fintype.expect_eq_sum_div_card, row_mean, half_avg, product_avg]
    simp [c, m, avg]
  let k := (1 + max l r)/2
  have hk : 0 ≤ k := by unfold k; positivity
  have hc : ‖vec (T.avg c)‖ ≤ k * ‖vec c‖ := by
    apply le_trans (P.product_bound Q c (a := l) (b := 1) ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (by unfold k; linarith [le_max_left l r]) (norm_nonneg _)
    · rw [← norm_reindex (Equiv.prodComm U V), ← norm_reindex (Equiv.prodComm U V) c]
      exact hp.rows hl (fun x : U × V => m x.2) (fun _ => hm)
    · simpa only [one_mul] using (Q.rows V).nonexpansive c
  have hz' : ‖vec (T.avg z)‖ ≤ k * ‖vec z‖ := by
    let L : Walk (V × U) D := fun d => Equiv.prodCongr (P d) (Equiv.refl U)
    apply le_trans (P.product_bound Q z (a := 1) (b := r) ?_ (hq.rows hr z hz))
    · exact mul_le_mul_of_nonneg_right (by unfold k; linarith [le_max_right l r]) (norm_nonneg _)
    · rw [one_mul]; exact L.nonexpansive z
  apply le_of_sq_le_sq _ (mul_nonneg hk (norm_nonneg _))
  have sub : vec (T.avg f) - vec (T.avg c) = vec (T.avg z) :=
    (map_sub T.op (vec f) (vec c)).symm
  change ‖vec (T.avg f)‖ ^ 2 ≤ (k * ‖vec f‖) ^ 2
  rw [mul_pow, proj f, proj (T.avg f), ec, etc, sub, mul_add]
  exact add_le_add ((pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq (mul_pow _ _ _))
    ((pow_le_pow_left₀ (norm_nonneg _) hz' 2).trans_eq (mul_pow _ _ _))

end Walk
end
end PcpForPpad
