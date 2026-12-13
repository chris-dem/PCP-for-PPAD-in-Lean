import PcpForPpadFormalizationAndCleanup.Soundness.Concrete
import PcpForPpadFormalizationAndCleanup.Soundness.Charging
import PcpForPpadFormalizationAndCleanup.Soundness.Constants
import PcpForPpadFormalizationAndCleanup.Decoding

/-!
# The soundness chain in the replica space

Section 6 of the paper, in the concrete replica space: coordinates `(i, r)` with a
base coordinate `i` and a replica `r`, the paper's replica norm `‖·‖_rep`
(`repNorm`), and coordinatewise clipping to `[-1, 2]`.

* `coarse_sync_bound`, `coarse_sync_lt`: Lemma 6.4 (coarse synchronization).
* `fine_residual_bound`: Lemma 6.5 (fine residual), from the pointwise error bound.
* `endpoint_proximity_concrete`: Theorem 6.6 (endpoint proximity).
* `decoding_core`: Corollary 6.7: the rounded first block of the replica means is
  close to the encoding of a desired endpoint.

The gate-level circuit is not formalized. What its direct cones guarantee
(Lemma 5.1) and how failures are classified (Lemma 6.3) enter as hypotheses, in the
form in which the paper's proofs use them.
-/

namespace PcpForPpad

variable {I R : Type*} [Fintype I] [Fintype R]

/-- The paper's replica norm, `‖Y‖_rep² = (1/(mR)) ∑ᵢ ∑ᵣ Y_{ir}²` with `4m` base
coordinates: twice the root mean square.

Paper: `lem:coarse-sync`.

[Final Version, Coarse synchronization, p. 6](../../paper/PCP-for-PPAD-final.pdf#page=6) -/
noncomputable def repNorm (Y : EuclideanSpace ℝ (I × R)) : ℝ :=
  2 * Real.sqrt ((∑ p, Y p ^ 2) / Fintype.card (I × R))

lemma norm_eq_sqrt_sum (Y : EuclideanSpace ℝ (I × R)) : ‖Y‖ = Real.sqrt (∑ p, Y p ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]

lemma repNorm_eq (Y : EuclideanSpace ℝ (I × R)) :
    repNorm Y = 2 / Real.sqrt (Fintype.card (I × R)) * ‖Y‖ := by
  rw [repNorm, norm_eq_sqrt_sum, Real.sqrt_div' _ (Nat.cast_nonneg _)]
  ring

lemma repNorm_const_pos [Nonempty I] [Nonempty R] :
    0 < 2 / Real.sqrt (Fintype.card (I × R)) := by
  have : (0 : ℝ) < Fintype.card (I × R) := by exact_mod_cast Fintype.card_pos
  positivity

lemma repNorm_nonneg (Y : EuclideanSpace ℝ (I × R)) : 0 ≤ repNorm Y := by
  unfold repNorm; positivity

lemma repNorm_add_le (Y Z : EuclideanSpace ℝ (I × R)) :
    repNorm (Y + Z) ≤ repNorm Y + repNorm Z := by
  rw [repNorm_eq, repNorm_eq, repNorm_eq, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

lemma repNorm_smul (c : ℝ) (Y : EuclideanSpace ℝ (I × R)) :
    repNorm (c • Y) = |c| * repNorm Y := by
  rw [repNorm_eq, repNorm_eq, norm_smul, Real.norm_eq_abs]; ring

lemma repNorm_le_of_abs_le {Y Z : EuclideanSpace ℝ (I × R)} (h : ∀ p, |Y p| ≤ |Z p|) :
    repNorm Y ≤ repNorm Z := by
  unfold repNorm
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun p _ => sq_le_sq.2 (h p)

lemma repNorm_le_of_few_bad [Nonempty I] [Nonempty R] (Y : EuclideanSpace ℝ (I × R)) (S : Finset (I × R))
    {a B θ : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hgood : ∀ p ∉ S, |Y p| ≤ a) (hbad : ∀ p ∈ S, |Y p| ≤ B)
    (hS : (S.card : ℝ) ≤ θ * Fintype.card (I × R)) :
    repNorm Y ≤ 2 * (a + B * Real.sqrt θ) := by
  have := rms_le_of_few_bad (fun p => Y p) S ha hB hθ hgood hbad hS
  unfold repNorm; linarith

/-- **Lemma 6.4 (coarse synchronization), quantitative form.** Let `A` fix the
replica-constant vectors and contract their complement by `1 - κ`. Let `X` and `A X`
have entries in `[-1, 2]`, and let `|X - A X| ≤ a` outside a set of failed
coordinates of density at most `θ`. Then `κ ‖X - X̄‖_rep ≤ 2a + 6√θ`, whatever the
decisions are. With `a = 2βB₁ + C_ar ε` and `θ = C_tot δ` this is the left side of
the coarse budget.

Paper: `lem:coarse-sync`.

[Final Version, Coarse synchronization, p. 6](../../paper/PCP-for-PPAD-final.pdf#page=6) -/
theorem coarse_sync_bound [Nonempty I] [Nonempty R] (A : EuclideanSpace ℝ (I × R) →ₗ[ℝ] EuclideanSpace ℝ (I × R))
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hAK : ∀ y ∈ replicaConst I R, A y = y)
    (hgap : ∀ y, ‖A (y - replicaMean y)‖ ≤ (1 - κ) * ‖y - replicaMean y‖)
    (X : EuclideanSpace ℝ (I × R)) (hX : ∀ p, X p ∈ Set.Icc (-1 : ℝ) 2)
    (hAX : ∀ p, A X p ∈ Set.Icc (-1 : ℝ) 2)
    (failed : Finset (I × R)) {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ θ)
    (hgood : ∀ p ∉ failed, |X p - A X p| ≤ a)
    (hfail : (failed.card : ℝ) ≤ θ * Fintype.card (I × R)) :
    κ * repNorm (X - replicaMean X) ≤ 2 * a + 6 * Real.sqrt θ := by
  have h1 := coarse_sync (replicaConst I R) A hκ hκ1 hAK
    (fun y => by rw [starProjection_replicaConst]; exact hgap y) X
  rw [starProjection_replicaConst] at h1
  have h2 : κ * repNorm (X - replicaMean X) ≤ repNorm (X - A X) := by
    rw [repNorm_eq, repNorm_eq]
    have hc := repNorm_const_pos (I := I) (R := R)
    nlinarith
  have h3 : repNorm (X - A X) ≤ 2 * (a + 3 * Real.sqrt θ) :=
    repNorm_le_of_few_bad _ failed ha (by norm_num) hθ
      (fun p hp => by simpa using hgood p hp)
      (fun p _ => by
        have := hX p; have := hAX p
        simp only [PiLp.sub_apply, abs_le]
        constructor <;> linarith [(hX p).1, (hX p).2, (hAX p).1, (hAX p).2])
      hfail
  linarith

/-- **Lemma 6.4 (coarse synchronization).** Under the coarse budget
`(2a + 6√θ)/κ < d_sync`, every such assignment has `‖X - X̄‖_rep < d_sync`.

Paper: `lem:coarse-sync`, `eq:coarse-budget`.

[Final Version, Coarse synchronization, p. 6](../../paper/PCP-for-PPAD-final.pdf#page=6)
[Final Version, Synchronization budget, p. 7](../../paper/PCP-for-PPAD-final.pdf#page=7) -/
theorem coarse_sync_lt [Nonempty I] [Nonempty R] (A : EuclideanSpace ℝ (I × R) →ₗ[ℝ] EuclideanSpace ℝ (I × R))
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hAK : ∀ y ∈ replicaConst I R, A y = y)
    (hgap : ∀ y, ‖A (y - replicaMean y)‖ ≤ (1 - κ) * ‖y - replicaMean y‖)
    (X : EuclideanSpace ℝ (I × R)) (hX : ∀ p, X p ∈ Set.Icc (-1 : ℝ) 2)
    (hAX : ∀ p, A X p ∈ Set.Icc (-1 : ℝ) 2)
    (failed : Finset (I × R)) {a θ dsync : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ θ)
    (hgood : ∀ p ∉ failed, |X p - A X p| ≤ a)
    (hfail : (failed.card : ℝ) ≤ θ * Fintype.card (I × R))
    (hbudget : (2 * a + 6 * Real.sqrt θ) / κ < dsync) :
    repNorm (X - replicaMean X) < dsync := by
  have h := coarse_sync_bound A hκ hκ1 hAK hgap X hX hAX failed ha hθ hgood hfail
  rw [div_lt_iff₀ hκ] at hbudget
  nlinarith

/-- **Lemma 6.5 (fine residual), from the pointwise bound.** Suppose that every
entry of the residual `f = X - clip(A X + β v(X̄))` obeys
`|f| ≤ C_ar ε + β |v̂ - v| + 3βB₁·1[unstable] + 3·1[failed]`, with unstable entries
of density at most `q₀` and failed ones of density at most `θ = C_tot δ`, and that
the estimator is accurate, `‖v̂ - v‖_rep < c_* κ / 100`. Under the choice of `q₀`
and the fine budget, `‖f‖_rep < β c_* κ / 2`.

The pointwise bound itself is what the paper derives from the gadget guarantee and
the direct-cone bounds (first two paragraphs of its proof); here it is a hypothesis.

Paper: `lem:fine-residual`.

[Final Version, Fine residual, p. 6](../../paper/PCP-for-PPAD-final.pdf#page=6) -/
theorem fine_residual_bound [Nonempty I] [Nonempty R] [DecidableEq I] [DecidableEq R]
    (f w vbar : EuclideanSpace ℝ (I × R))
    (failed unstable : Finset (I × R)) {Car ε β B₁ q₀ θ cstar κ : ℝ}
    (hCar : 0 ≤ Car) (hε : 0 ≤ ε) (hβ : 0 < β) (hB : 0 ≤ B₁) (hq : 0 ≤ q₀) (hθ : 0 ≤ θ)
    (hpt : ∀ p, |f p| ≤ Car * ε + β * |w p - vbar p| +
      (if p ∈ unstable then 3 * β * B₁ else 0) + (if p ∈ failed then 3 else 0))
    (hU : (unstable.card : ℝ) ≤ q₀ * Fintype.card (I × R))
    (hF : (failed.card : ℝ) ≤ θ * Fintype.card (I × R))
    (hest : repNorm (w - vbar) < cstar * κ / 100)
    (hq₀ : 20 * (B₁ + 1) * Real.sqrt q₀ < cstar * κ / 20)
    (hfine : 2 * Car * ε + 6 * Real.sqrt θ < β * cstar * κ / 20) :
    repNorm f < β * cstar * κ / 2 := by
  set g1 : EuclideanSpace ℝ (I × R) := WithLp.toLp 2 fun _ => Car * ε
  set g2 : EuclideanSpace ℝ (I × R) := β • (w - vbar)
  set g3 : EuclideanSpace ℝ (I × R) :=
    WithLp.toLp 2 fun p => if p ∈ unstable then 3 * β * B₁ else 0
  set g4 : EuclideanSpace ℝ (I × R) := WithLp.toLp 2 fun p => if p ∈ failed then 3 else 0
  set g : EuclideanSpace ℝ (I × R) :=
    WithLp.toLp 2 fun p => |g1 p| + |g2 p| + |g3 p| + |g4 p|
  have hCe : 0 ≤ Car * ε := mul_nonneg hCar hε
  have h3B : (0 : ℝ) ≤ 3 * β * B₁ := by positivity
  have e1 : ∀ p, |g1 p| = Car * ε := fun p => by simp [g1, abs_of_nonneg hCe]
  have e2 : ∀ p, |g2 p| = β * |w p - vbar p| := fun p => by
    simp [g2, abs_mul, abs_of_pos hβ]
  have e3 : ∀ p, |g3 p| = if p ∈ unstable then 3 * β * B₁ else 0 := fun p => by
    by_cases hp : p ∈ unstable <;> simp [g3, hp, abs_of_nonneg h3B]
  have e4 : ∀ p, |g4 p| = if p ∈ failed then 3 else 0 := fun p => by
    by_cases hp : p ∈ failed <;> simp [g4, hp]
  have hfg : repNorm f ≤ repNorm g := by
    apply repNorm_le_of_abs_le
    intro p
    have hg : g p = |g1 p| + |g2 p| + |g3 p| + |g4 p| := rfl
    rw [hg, abs_of_nonneg (a := |g1 p| + |g2 p| + |g3 p| + |g4 p|) (by positivity),
      e1, e2, e3, e4]
    exact hpt p
  have hsplit : g = WithLp.toLp 2 (fun p => |g1 p|) + WithLp.toLp 2 (fun p => |g2 p|) +
      WithLp.toLp 2 (fun p => |g3 p|) + WithLp.toLp 2 (fun p => |g4 p|) := by
    ext p; simp [g]
  have habs : ∀ h : EuclideanSpace ℝ (I × R),
      repNorm (WithLp.toLp 2 (fun p => |h p|)) = repNorm h := by
    intro h; apply le_antisymm <;> apply repNorm_le_of_abs_le <;> intro p <;> simp
  have b1 : repNorm g1 ≤ 2 * (Car * ε) := by
    have := repNorm_le_of_few_bad g1 ∅ (a := Car * ε) (B := 0) (θ := 0) hCe le_rfl le_rfl
      (fun p _ => (e1 p).le) (by simp) (by simp)
    simpa using this
  have b2 : repNorm g2 = β * repNorm (w - vbar) := by
    rw [repNorm_smul, abs_of_pos hβ]
  have b3 : repNorm g3 ≤ 2 * (3 * β * B₁ * Real.sqrt q₀) := by
    have := repNorm_le_of_few_bad g3 unstable (a := 0) (B := 3 * β * B₁) (θ := q₀) le_rfl h3B hq
      (fun p hp => by simp [e3 p, hp]) (fun p hp => by simp [e3 p, hp]) hU
    simpa using this
  have b4 : repNorm g4 ≤ 2 * (3 * Real.sqrt θ) := by
    have := repNorm_le_of_few_bad g4 failed (a := 0) (B := 3) (θ := θ) le_rfl (by norm_num) hθ
      (fun p hp => by simp [e4 p, hp]) (fun p hp => by simp [e4 p, hp]) hF
    simpa using this
  have htri : repNorm g ≤ repNorm g1 + repNorm g2 + repNorm g3 + repNorm g4 := by
    set a1 : EuclideanSpace ℝ (I × R) := WithLp.toLp 2 (fun p => |g1 p|)
    set a2 : EuclideanSpace ℝ (I × R) := WithLp.toLp 2 (fun p => |g2 p|)
    set a3 : EuclideanSpace ℝ (I × R) := WithLp.toLp 2 (fun p => |g3 p|)
    set a4 : EuclideanSpace ℝ (I × R) := WithLp.toLp 2 (fun p => |g4 p|)
    have t1 := repNorm_add_le (a1 + a2 + a3) a4
    have t2 := repNorm_add_le (a1 + a2) a3
    have t3 := repNorm_add_le a1 a2
    have k1 : repNorm a1 = repNorm g1 := habs g1
    have k2 : repNorm a2 = repNorm g2 := habs g2
    have k3 : repNorm a3 = repNorm g3 := habs g3
    have k4 : repNorm a4 = repNorm g4 := habs g4
    rw [hsplit]
    linarith
  have hck : 0 < cstar * κ := by linarith [repNorm_nonneg (w - vbar)]
  have hclose := fine_budget_closes hβ hB (Real.sqrt_nonneg q₀) hq₀ hfine
  have hest' : β * repNorm (w - vbar) ≤ β * (cstar * κ / 20) := by
    apply mul_le_mul_of_nonneg_left _ hβ.le; linarith
  linarith [hfg, htri, b1, b2, b3, b4, hclose, hest']

/-- The contradiction tests displacement only at the given replica mean.
Paper: `lem:mean`.

[Final Version, Displacement at the mean, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
theorem endpoint_proximity_at_mean [Nonempty I] [Nonempty R]
    (A : EuclideanSpace ℝ (I × R) →ₗ[ℝ] EuclideanSpace ℝ (I × R))
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hAK : ∀ y ∈ replicaConst I R, A y = y)
    (hgap : ∀ y, ‖A (y - replicaMean y)‖ ≤ (1 - κ) * ‖y - replicaMean y‖)
    (v : EuclideanSpace ℝ (I × R) → EuclideanSpace ℝ (I × R))
    (hvK : ∀ y ∈ replicaConst I R, v y ∈ replicaConst I R)
    (X : EuclideanSpace ℝ (I × R)) {β cstar : ℝ}
    (hdisp : cstar * β ≤ repNorm (clipE (-1) 2 (replicaMean X + β • v (replicaMean X)) -
      replicaMean X))
    (hres : repNorm (X - clipE (-1) 2 (A X + β • v (replicaMean X))) < β * cstar * κ) :
    False := by
  set c := 2 / Real.sqrt (Fintype.card (I × R)) with hc
  have hc0 : 0 < c := repNorm_const_pos
  have h := endpoint_proximity (replicaConst I R) A hκ hκ1 hAK
    (fun y => by rw [starProjection_replicaConst]; exact hgap y) (clipE (-1) 2)
    (clipE_nonexpansive _ _) (fun y hy => clipE_mem_replicaConst _ _ y hy) v hvK
    (fun Y => Y = replicaMean X)
    (β := β) (cstar := cstar / c)
    (fun Y hY => by
      subst Y
      have := hdisp
      rw [repNorm_eq] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hc0]; linarith)
    X (by
      rw [starProjection_replicaConst]
      intro _
      have := hres
      rw [repNorm_eq] at this
      rw [show β * (cstar / c) * κ = β * cstar * κ / c by ring, lt_div_iff₀ hc0]
      linarith)
  rw [starProjection_replicaConst] at h
  exact h rfl

/-- **Theorem 6.6 (endpoint proximity), in the replica space.** If the field `v`
maps repeated vectors to repeated vectors and has the displacement property (the
clipped step moves every far point by at least `c_* β` in `‖·‖_rep`), and if the
fine residual is below `β c_* κ` whenever the mean is far, then the mean is not
far.

Paper: `thm:proximity`.

[Final Version, Endpoint proximity, p. 5](../../paper/PCP-for-PPAD-final.pdf#page=5) -/
theorem endpoint_proximity_concrete [Nonempty I] [Nonempty R]
    (A : EuclideanSpace ℝ (I × R) →ₗ[ℝ] EuclideanSpace ℝ (I × R))
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hAK : ∀ y ∈ replicaConst I R, A y = y)
    (hgap : ∀ y, ‖A (y - replicaMean y)‖ ≤ (1 - κ) * ‖y - replicaMean y‖)
    (v : EuclideanSpace ℝ (I × R) → EuclideanSpace ℝ (I × R))
    (hvK : ∀ y ∈ replicaConst I R, v y ∈ replicaConst I R)
    (far : EuclideanSpace ℝ (I × R) → Prop) {β cstar : ℝ}
    (hdisp : ∀ Y, far Y → cstar * β ≤ repNorm (clipE (-1) 2 (Y + β • v Y) - Y))
    (X : EuclideanSpace ℝ (I × R))
    (hres : far (replicaMean X) →
      repNorm (X - clipE (-1) 2 (A X + β • v (replicaMean X))) < β * cstar * κ) :
    ¬ far (replicaMean X) := by
  intro hf
  exact endpoint_proximity_at_mean A hκ hκ1 hAK hgap v hvK X (hdisp _ hf) (hres hf)

/-- **Corollary 6.7 (decoding core).** Base coordinates are `(block, position)` with
four blocks. Let the desired endpoints be finitely many repeated vectors, each with
first block equal to a binary word. Under the hypotheses of Theorem 6.6, with "far"
meaning `‖Y - P‖_rep > 10τ` for every endpoint `P`, rounding the first block of the
replica means at `1/2` gives a word within relative Hamming distance `4(10τ)²` of
the word of some endpoint.

Paper: `cor:decoding-core`, `thm:main`.

[Final Version, Original decoding chain, p. 7](../../paper/PCP-for-PPAD-final.pdf#page=7)
[Final Version, Quasilinear PCP for PPAD, p. 2](../../paper/PCP-for-PPAD-final.pdf#page=2) -/
theorem decoding_core [Nonempty R] {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : EuclideanSpace ℝ ((Fin 4 × ι) × R) →ₗ[ℝ] EuclideanSpace ℝ ((Fin 4 × ι) × R))
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hAK : ∀ y ∈ replicaConst (Fin 4 × ι) R, A y = y)
    (hgap : ∀ y, ‖A (y - replicaMean y)‖ ≤ (1 - κ) * ‖y - replicaMean y‖)
    (v : EuclideanSpace ℝ ((Fin 4 × ι) × R) → EuclideanSpace ℝ ((Fin 4 × ι) × R))
    (hvK : ∀ y ∈ replicaConst (Fin 4 × ι) R, v y ∈ replicaConst (Fin 4 × ι) R)
    {β cstar τ : ℝ}
    (ends : Finset (EuclideanSpace ℝ ((Fin 4 × ι) × R)))
    (word : EuclideanSpace ℝ ((Fin 4 × ι) × R) → ι → Bool)
    (hendsK : ∀ P ∈ ends, P ∈ replicaConst (Fin 4 × ι) R)
    (hword : ∀ P ∈ ends, ∀ j r, P ((0, j), r) = bitR (word P j))
    (hdisp : ∀ Y, (∀ P ∈ ends, 10 * τ < repNorm (Y - P)) →
      cstar * β ≤ repNorm (clipE (-1) 2 (Y + β • v Y) - Y))
    (X : EuclideanSpace ℝ ((Fin 4 × ι) × R))
    (hres : (∀ P ∈ ends, 10 * τ < repNorm (replicaMean X - P)) →
      repNorm (X - clipE (-1) 2 (A X + β • v (replicaMean X))) < β * cstar * κ)
    (r₀ : R) :
    ∃ P ∈ ends, ((Finset.univ.filter fun j => roundHalf (replicaMean X ((0, j), r₀)) ≠
      word P j).card : ℝ) / Fintype.card ι ≤ 4 * (10 * τ) ^ 2 := by
  have hnf := endpoint_proximity_concrete A hκ hκ1 hAK hgap v hvK
    (fun Y => ∀ P ∈ ends, 10 * τ < repNorm (Y - P)) hdisp X hres
  simp only [not_forall, not_lt, exists_prop] at hnf
  obtain ⟨P, hP, hclose⟩ := hnf
  refine ⟨P, hP, rel_hamming_round_le _ _ ?_⟩
  -- the first block of a repeated vector costs at most its replica norm
  set Y := replicaMean X - P with hY
  have hYK : Y ∈ replicaConst (Fin 4 × ι) R := by
    refine Submodule.sub_mem _ ?_ (hendsK P hP)
    intro i r r'; simp [replicaMean]
  have hYp : ∀ j, replicaMean X ((0, j), r₀) - bitR (word P j) = Y ((0, j), r₀) := by
    intro j; simp [hY, hword P hP j r₀]
  simp_rw [hYp]
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsum : (Fintype.card R : ℝ) * ∑ j, Y ((0, j), r₀) ^ 2 ≤ ∑ p, Y p ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin 4 × ι, ∑ r, Y (i, r) ^ 2 = Fintype.card R * Y (i, r₀) ^ 2 := by
      intro i; rw [Finset.sum_congr rfl (fun r _ => by rw [hYK i r r₀])]; simp
    simp_rw [hrow, ← Finset.mul_sum]
    gcongr
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun b => ∑ j, Y ((b, j), r₀) ^ 2)
      (fun b _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ 0)
  have hcard : (Fintype.card ((Fin 4 × ι) × R) : ℝ) =
      4 * Fintype.card ι * Fintype.card R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hrep : repNorm Y ^ 2 = 4 * ((∑ p, Y p ^ 2) / Fintype.card ((Fin 4 × ι) × R)) := by
    rw [repNorm, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hle : repNorm Y ^ 2 ≤ (10 * τ) ^ 2 :=
    pow_le_pow_left₀ (repNorm_nonneg Y) hclose 2
  rw [hrep, hcard] at hle
  have h4 : 4 * ((∑ p, Y p ^ 2) / (4 * (Fintype.card ι : ℝ) * Fintype.card R)) =
      (∑ p, Y p ^ 2) / ((Fintype.card ι : ℝ) * Fintype.card R) := by
    field_simp
  rw [h4, div_le_iff₀ (by positivity)] at hle
  rw [div_le_iff₀ hι]
  have hfin := hsum.trans hle
  have hre : (10 * τ) ^ 2 * ((Fintype.card ι : ℝ) * Fintype.card R) =
      Fintype.card R * ((10 * τ) ^ 2 * Fintype.card ι) := by ring
  rw [hre] at hfin
  exact le_of_mul_le_mul_left hfin hR

end PcpForPpad
