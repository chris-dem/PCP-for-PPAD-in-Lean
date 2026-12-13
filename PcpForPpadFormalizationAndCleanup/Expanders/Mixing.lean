import PcpForPpadFormalizationAndCleanup.Expanders.Spectral
import PcpForPpadFormalizationAndCleanup.Foundations.Probability
import PcpForPpadFormalizationAndCleanup.Soundness.Constants

namespace PcpForPpad
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace Walk
variable {V D U B : Type} [Fintype V] [Fintype D] [Fintype U] [Fintype B]
variable [Nonempty V] [Nonempty D] {P : Walk V D} {l : ℝ}

/-- Auxiliary. Centering in the uniform law. -/
def dev (f : V → ℝ) (x : V) := f x - 𝔼 i, f i

lemma dev_zero (f : V → ℝ) : (𝔼 i, dev f i) = 0 := by
  simp [dev, expect_sub_distrib]

/-- Paper: `lem:mixing`.

[Final Version, Mixing and collisions, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem center_projection (f : V → ℝ) :
    (centeredSpace V).starProjection (vec f) = vec (dev f) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (dev_zero f)
  intro w hw
  have he : vec f - vec (dev f) = vec (fun _ : V => 𝔼 i, f i) := by
    ext; simp [vec, dev]
  rw [he]
  change ⟪vec (fun _ : V => 𝔼 i, f i), vec w⟫ = 0
  rw [dot, ← Finset.mul_sum, ← Fintype.card_mul_expect, show (𝔼 i, w i) = 0 from hw]
  simp

/-- Auxiliary. -/
def spread (f : V → ℝ) := 𝔼 x, (dev f x)^2

omit [Nonempty V] in
lemma spread_pos (f : V → ℝ) : 0 ≤ spread f := expect_nonneg fun _ _ => sq_nonneg _

lemma spread_eq (f : V → ℝ) : spread f = (𝔼 x, f x ^ 2) - (𝔼 x, f x)^2 := by
  simpa only [Law.scatter, Law.uniform_moment, spread, dev] using (Law.uniform V).scatter_eq f

omit [Nonempty V] in
lemma dev_avg (P : Walk V D) (f : V → ℝ) : dev (P.avg f) = P.avg (dev f) := by
  ext x
  rw [dev, stationary]
  simp [avg, dev, expect_sub_distrib]

lemma dev_mul (f g : V → ℝ) :
    (𝔼 x, dev f x * dev g x) = (𝔼 x, f x * g x) - (𝔼 x, f x) * 𝔼 x, g x := by
  simp only [dev, sub_mul, mul_sub, expect_sub_distrib, ← expect_mul, ← mul_expect,
    Fintype.expect_const]
  ring

/-- Paper: `lem:mixing`.

[Final Version, Mixing and collisions, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem Contracts.variance (h : P.Contracts l) (f : V → ℝ) :
    spread (P.avg f) ≤ l^2 * spread f := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) (h _ (dev_zero f)) 2
  rw [mul_pow, norm_sq, norm_sq] at hs
  unfold spread
  rw [dev_avg, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hs (by positivity)

/-- Paper: `lem:mixing`.

[Final Version, Mixing and collisions, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem Contracts.bilinear (h : P.Contracts l) (hl : 0 ≤ l) (f g : V → ℝ) :
    |(𝔼 x, f x * P.avg g x) - (𝔼 x, f x) * 𝔼 x, g x| ≤
      l * Real.sqrt (spread f * spread g) := by
  have he := dev_mul f (P.avg g)
  rw [stationary] at he
  rw [← he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg (spread_pos f) (spread_pos g))]
  apply (expect_mul_sq_le_sq_mul_sq univ (dev f) (dev (P.avg g))).trans
  exact (mul_le_mul_of_nonneg_left (h.variance g) (spread_pos f)).trans_eq (by ring)

/-- Auxiliary. -/
def hit (S : Set V) : V → ℝ := S.indicator (fun _ => 1)

/-- Auxiliary. -/
def density (S : Set V) := 𝔼 x, hit S x

omit [Nonempty V] in
lemma density_card (S : Set V) [DecidablePred (· ∈ S)] :
    density S = (univ.filter (· ∈ S)).card / (Fintype.card V : ℝ) := by
  simp [density, hit, Fintype.expect_eq_sum_div_card, Set.indicator]

lemma density_nonneg (S : Set V) : 0 ≤ density S := by
  classical
  rw [density_card]; positivity

lemma spread_hit (S : Set V) : spread (hit S) = density S * (1 - density S) := by
  have he (x : V) : hit S x ^ 2 = hit S x := by
    by_cases h : x ∈ S <;> simp [hit,h]
  rw [spread_eq]
  simp only [he, density]; ring

/-- Paper: `lem:mixing`.

[Final Version, Mixing and collisions, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem Contracts.edges (h : P.Contracts l) (hl : 0 ≤ l) (S T : Set V) :
    (𝔼 x, hit S x * P.avg (hit T) x) ≤
      density S * density T + l * Real.sqrt (density S * density T) := by
  have hv (A : Set V) : spread (hit A) ≤ density A := by
    rw [spread_hit]; nlinarith [sq_nonneg (density A)]
  apply sub_le_iff_le_add'.mp
  apply (le_abs_self _).trans ((h.bilinear hl (hit S) (hit T)).trans _)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul (hv S) (hv T)
    (spread_pos _) (density_nonneg _))) hl

/-- Each part sees a possibly different walk on the next part.
Paper: `lem:mixing`.

[Final Version, Mixing and collisions, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem four_parts (W : Fin 4 → Walk V D) (h : ∀ i, (W i).Contracts l) (hl : 0 ≤ l)
    (r : Equiv.Perm (Fin 4)) (S : Fin 4 → Set V) :
    let p := 𝔼 i, density (S i)
    (𝔼 i, 𝔼 x, hit (S i) x * (W i).avg (hit (S (r i))) x) ≤ 4*p^2 + l*p := by
  let a := fun i => density (S i)
  let p := 𝔼 i, a i
  have ub (i) : a i ≤ 4*p := by
    have e : 4*p = ∑ j, a j := by simpa [p] using Fintype.card_mul_expect a
    rw [e]
    exact single_le_sum (fun j _ => density_nonneg (S j)) (mem_univ i)
  apply le_trans (b := 𝔼 i, (4*p*a (r i) + l*((a i + a (r i))/2)))
  · apply expect_le_expect
    intro i _
    apply ((h i).edges hl _ _).trans
    apply add_le_add (mul_le_mul_of_nonneg_right (ub i) (density_nonneg _))
    apply mul_le_mul_of_nonneg_left _ hl
    have hi := density_nonneg (S i)
    have hj := density_nonneg (S (r i))
    apply Real.sqrt_le_iff.mpr
    unfold a
    exact ⟨by linarith, by nlinarith [sq_nonneg (density (S i) - density (S (r i)))]⟩
  · have e := Fintype.expect_equiv r (fun i => a (r i)) a (fun _ => rfl)
    rw [expect_add_distrib, ← mul_expect, ← mul_expect, ← expect_div,
      expect_add_distrib, e]
    unfold p a
    exact le_of_eq (by ring)

/-- Partition the agreeing edges by the common output.
Paper: `lem:mixing`.

[Final Version, Mixing and collisions, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem Contracts.collision [DecidableEq U] (h : P.Contracts l) (hl : 0 ≤ l) (f : V → U) :
    let s := ∑ u, density {x | f x = u} ^ 2
    (𝔼 x, 𝔼 d, if f x = f (P d x) then (1:ℝ) else 0) ≤ s + l*(1-s) := by
  let A := fun u => {x | f x = u}
  have total : ∑ u, density (A u) = 1 := by
    simp [density, ← expect_sum_comm, A, hit, Set.indicator]
  have each (u) : (𝔼 x, hit (A u) x * P.avg (hit (A u)) x) ≤
      density (A u)^2 + l*(density (A u) - density (A u)^2) := by
    have b := (abs_le.mp (h.bilinear hl (hit (A u)) (hit (A u)))).2
    rw [← sq, ← sq, Real.sqrt_sq (spread_pos _), spread_hit] at b
    unfold density at b ⊢
    linarith
  have e := sum_le_sum (s := univ) (fun u _ => each u)
  rw [sum_add_distrib, ← Finset.mul_sum, sum_sub_distrib, total] at e
  apply le_trans _ e
  simp only [← expect_sum_comm, avg, mul_expect]
  apply expect_le_expect
  intro x _
  apply expect_le_expect
  intro d _
  simp [hit, A, Set.indicator, eq_comm (a := f x)]


omit [Nonempty V] in
lemma density_mono {S T : Set V} (h : S ⊆ T) : density S ≤ density T := by
  apply expect_le_expect
  intro i _
  by_cases hi : i ∈ S
  · simp [hit, hi, h hi]
  · simp [hit, hi, Set.indicator]; split <;> norm_num

omit [Nonempty V] in
lemma density_union (S T : Set V) : density (S ∪ T) ≤ density S + density T := by
  unfold density
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro i _
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> norm_num [hit,hs,ht]

lemma uniform_prob (S : Set V) [DecidablePred (· ∈ S)] :
    ((Law.uniform V).prob (· ∈ S) : ℝ) = density S := by
  unfold Law.prob
  rw [← Law.moment_cast, Law.uniform_moment]
  apply expect_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [hx, hit]

lemma deviation (f : V → ℝ) {t : ℝ} (ht : 0 < t) :
    density {x | t ≤ |dev f x|} ≤ spread f / t^2 := by
  classical
  rw [← uniform_prob]
  simpa only [Set.mem_ofPred, Law.scatter, Law.uniform_moment, spread, dev] using!
    (Law.uniform V).deviation f ht

/-- Auxiliary. All labels going into the same set count separately. -/
def heavy (P : Walk V D) (S : Set V) (t : ℝ) := {x | t ≤ P.avg (hit S) x}

/-- Paper: `lem:heavy`.

[Final Version, Exceptional neighborhoods, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem Contracts.threshold (h : P.Contracts l) (S : Set V) {t : ℝ} (ht : density S < t) :
    density (P.heavy S t) ≤ l^2 * (density S * (1-density S)) / (t-density S)^2 := by
  refine (density_mono ?_).trans ((deviation (P.avg (hit S)) (sub_pos.mpr ht)).trans ?_)
  · intro x hx
    change t - density S ≤ |dev (P.avg (hit S)) x|
    apply le_trans _ (le_abs_self _)
    rw [dev, stationary]
    exact sub_le_sub (show t ≤ P.avg (hit S) x from hx) le_rfl
  · rw [← spread_hit]
    exact div_le_div_of_nonneg_right (h.variance _) (sq_nonneg _)

lemma Contracts.count (h : P.Contracts l) (S : Set V) {t : ℝ} (ht : density S < t) :
    density (P.heavy S t) ≤ l^2 * density S / (t-density S)^2 := by
  apply (h.threshold S ht).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (density S)]) (sq_nonneg _)

/-- Paper: `lem:heavy`.

[Final Version, Exceptional neighborhoods, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem Contracts.outer (h : P.Contracts l) (S : Set V) {δ : ℝ}
    (hd : 0 < δ) (hu : density S < δ/4) (hl : 0 ≤ l) (hb : l ≤ δ/16) :
    density (P.heavy S (δ/2) ∪ P.back.heavy S (δ/2)) ≤ density S/2 := by
  have ht : density S < δ/2 := by linarith
  apply (density_union _ _).trans
  apply (add_le_add (h.count S ht) (h.back.count S ht)).trans
  exact le_trans (le_of_eq (by ring)) (uncertainty_halves hd (density_nonneg S) hu hl hb)

/-- Paper: `lem:heavy`.

[Final Version, Exceptional neighborhoods, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem Contracts.inner (h : P.Contracts l) (S : Set V) {t : ℝ}
    (ht : 0 < t) (hu : density S ≤ t/2) :
    density (P.heavy S t) ≤ (2*l/t)^2 * density S := by
  apply (h.count S (show density S < t by linarith)).trans
  have e : (2*l/t)^2 * density S = l^2 * density S / (t/2)^2 := by
    field_simp
  rw [e]
  have := density_nonneg S
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) 2)

/-- Paper: `lem:heavy`.

[Final Version, Exceptional neighborhoods, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem Contracts.sixteenth (h : P.Contracts l) (S : Set V) {t : ℝ}
    (ht : 1/8 ≤ t) (hu : density S ≤ t/2) (hl : 0 ≤ l) (hb : l ≤ 1/64) :
    density (P.heavy S t) ≤ density S/16 := by
  have ht' : 0 < t := by linarith
  have he : 2*l/t ≤ 1/4 := (div_le_iff₀ ht').mpr (by linarith)
  apply (h.inner S ht' hu).trans
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2)
    (density_nonneg S)).trans_eq (by ring)

end Walk
end
end PcpForPpad
