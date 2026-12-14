import PcpForPpadFormalizationAndCleanup.Geometry.Envelope

namespace PcpForPpad
namespace Geo
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι]
variable {k : ℕ} {g : PathData k} {E : Word k → ι → Bool} {d : ℝ}
open Kind
open Leg
variable {a τ : ℝ} {e f l m : Leg k} {t s : ℝ}
variable {p q : Frame ι} {x y : Base ι}

/-- Auxiliary. -/
def ramp (z : ℝ) := max 0 (min 1 z)

/-- Auxiliary. -/
def back (s μ : ℝ) := min (ramp (s-1)) (ramp (2-2*μ))

/-- Auxiliary. -/
def blend (b : ℝ) (u v : Base ι) := (1-b) • u + b • v

/-- Paper: `lem:radial`.

[Final Version, Radial estimate, p. 21](../../paper/PCP-for-PPAD-final.pdf#page=21) -/
def radial (τ s μ : ℝ) (n T : Base ι) :=
  (ramp (1-s) - back s μ) • T + ((1-back s μ)/τ) • n

/-- Paper: `lem:radial`.

[Final Version, Radial estimate, p. 21](../../paper/PCP-for-PPAD-final.pdf#page=21) -/
def formula (τ : ℝ) (x z : Base ι) (p : Frame ι) :=
  let s := baseNorm (x-p.1)/τ
  blend (ramp (s-2)) (radial τ s (height x) (p.1-x) p.2) (z-x)

lemma ramp_mem (s : ℝ) : ramp s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma ramp_lo {s : ℝ} (h : s ≤ 0) : ramp s = 0 := max_eq_left ((min_le_right _ _).trans h)
lemma ramp_hi {s : ℝ} (h : 1 ≤ s) : ramp s = 1 := by simp [ramp,h]
lemma back_mem (s μ : ℝ) : back s μ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (ramp_mem _).1 (ramp_mem _).1,(min_le_left _ _).trans (ramp_mem _).2⟩

lemma weight (hτ : 0 < τ) (s μ : ℝ) :
    |ramp (1-s) - back s μ| ≤ 1 ∧ (1-back s μ)/τ ∈ Set.Icc (0:ℝ) (1/τ) := by
  obtain ⟨hl,hu⟩ := back_mem s μ
  obtain ⟨hp,hq⟩ := ramp_mem (1-s)
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,div_nonneg (by linarith) hτ.le,
    div_le_div_of_nonneg_right (by linarith) hτ.le⟩

lemma default_formula (hτ : 0 < τ) {z : Base ι} (h : 3*τ ≤ baseNorm (x-p.1)) :
    formula τ x z p = z-x := by
  have H : 1 ≤ baseNorm (x-p.1)/τ - 2 := by rw [le_sub_iff_add_le,le_div_iff₀ hτ]; linarith
  simp [formula,blend,ramp_hi H]

lemma pair_bounds {n T : Base ι} (ho : dot T n = 0) (c w : ℝ) :
    |c| * baseNorm T ≤ baseNorm (c • T + w • n) ∧
    |w| * baseNorm n ≤ baseNorm (c • T + w • n) := by
  have eq := sq_add (c • T) (w • n)
  rw [dot_scale,dot_comm,dot_scale,dot_comm n,ho,scale,scale] at eq
  constructor <;> apply le_of_sq_le_sq _ (nn _) <;> nlinarith [sq_nonneg (|c| * baseNorm T),
    sq_nonneg (|w| * baseNorm n)]

/-- Paper: `lem:radial`.

[Final Version, Radial estimate, p. 21](../../paper/PCP-for-PPAD-final.pdf#page=21) -/
theorem radial_bound {μ : ℝ} {n T : Base ι} (hτ : 0 < τ) (hd : d ≤ 1)
    (ht : d/2 ≤ baseNorm T) (ho : dot T n = 0) (hs : s = baseNorm n/τ) :
    d/4 ≤ baseNorm (radial τ s μ n T) := by
  obtain ⟨hc,hw⟩ := pair_bounds ho (ramp (1-s) - back s μ) ((1-back s μ)/τ)
  have he : |(1-back s μ)/τ| * baseNorm n = (1-back s μ)*s := by
    rw [abs_of_nonneg (weight hτ s μ).2.1,hs]; ring
  rw [he] at hw
  unfold radial
  by_cases hu : 1/2 ≤ |ramp (1-s)-back s μ|
  · nlinarith [mul_le_mul_of_nonneg_right hu (nn T)]
  have hs' : 0 ≤ s := hs.symm ▸ div_nonneg (nn n) hτ.le
  have hk : 1/4 ≤ (1-back s μ)*s := by
    by_cases h : s ≤ 1
    · have h₀ : back s μ = 0 := by
        rw [back,ramp_lo (by linarith : s-1 ≤ 0),min_eq_left (ramp_mem _).1]
      rw [h₀] at hu ⊢
      have hh : ramp (1-s) = 1-s := by rw [ramp,min_eq_right (by linarith : 1-s ≤ 1),max_eq_right (by linarith : 0 ≤ 1-s)]
      linarith [le_abs_self (ramp (1-s)-0)]
    · rw [ramp_lo (by linarith : 1-s ≤ 0)] at hu
      have hb : back s μ ≤ 1/2 := by linarith [neg_le_abs (0-back s μ)]
      nlinarith
  linarith

lemma reverse_norm (x y : Base ι) : baseNorm x ≤ baseNorm (x+y) + baseNorm y := by
  simpa [norm_scale] using norm_add (x+y) ((-1:ℝ) • y)

lemma cube_diff {x y : Base ι} (hx : inCube x) (hy : inCube y) (i : Fin 4 × ι) :
    |(x-y) i| ≤ 3 := by
  rw [PiLp.sub_apply]
  exact abs_le.mpr ⟨by linarith [(hx i).1,(hy i).2],by linarith [(hx i).2,(hy i).1]⟩

variable [Nonempty ι]

lemma diameter {x y : Base ι} (hx : inCube x) (hy : inCube y) : baseNorm (x-y) ≤ 6 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sum_blocks]
  have h (b : Fin 4) : ms (block (x-y) b) ≤ 9 := by
    simpa [ms,show (3:ℝ)^2 = 9 by norm_num] using expect_le_expect (s := (univ : Finset ι))
      (f := fun i => block (x-y) b i ^ 2) (g := fun _ => (3:ℝ)^2)
      (fun i _ => sq_le_sq.mpr ((cube_diff hx hy (b,i)).trans (le_abs_self _)))
  simpa [show (6:ℝ)^2 = 4*9 by norm_num] using sum_le_sum (s := (univ : Finset (Fin 4))) (fun b _ => h b)

lemma radial_height (H : Scales d a τ) (hn : nearest (curve g E a) x p)
    (hx : inCube x) (hr : baseNorm (x-p.1) ≤ 4*τ) (ht : height p.2 ≤ 0)
    (hs : 2 ≤ s) : 0 ≤ height (radial τ s (height x) (p.1-x) p.2) := by
  rw [radial,← dot_up,dot_comm,dot_add,dot_scale,dot_scale,dot_comm _ (up4 ι),dot_up,
    dot_comm _ (up4 ι),dot_up,height_sub,ramp_lo (by linarith : 1-s ≤ 0)]
  apply add_nonneg
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(back_mem s (height x)).1]) ht
  rcases le_total (height x) (1/2) with hh | hh
  · simp [back,ramp_hi (by linarith : 1 ≤ s-1),ramp_hi (by linarith : 1 ≤ 2-2*height x)]
  · rw [vertical H hn hx hh hr]; simp [pole_height]

/-- Paper: `lem:radial`.

[Final Version, Radial estimate, p. 21](../../paper/PCP-for-PPAD-final.pdf#page=21) -/
theorem raw_bound (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hn : nearest (curve g E a) x p) (hx : inCube x)
    (hr : baseNorm (x-p.1) ≤ 4*τ) (hf : FarFromEndpoints g.endpoint (endpoint g E a) τ x)
    (hh : height x ≤ 1) : d/64 ≤ baseNorm (formula τ x (top g E) p) := by
  let s := baseNorm (x-p.1)/τ
  let b := ramp (s-2)
  let G := radial τ s (height x) (p.1-x) p.2
  obtain ⟨ht,_,ht'⟩ := direction h hs hn.1
  obtain ⟨hb,hb'⟩ := ramp_mem (s-2)
  change 0 ≤ b at hb
  change b ≤ 1 at hb'
  change d/64 ≤ baseNorm ((1-b) • G + b • (top g E - x))
  by_cases hsmall : b ≤ d/64
  · have ho := perpendicular h H hn hx hr hf
    have hg : d/4 ≤ baseNorm G := radial_bound H.radius H.unit ht
      (by rw [show p.1-x = (-1:ℝ) • (x-p.1) by simp,dot_comm,dot_scale,dot_comm,ho,mul_zero])
      (by rw [swap])
    have h' := reverse_norm ((1-b) • G) (b • (top g E-x))
    rw [scale,scale,abs_of_nonneg hb,abs_of_nonneg (sub_nonneg.mpr hb')] at h'
    nlinarith [mul_le_mul_of_nonneg_left (diameter (top_cube g E) hx) hb,
      mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-b by linarith [H.unit]) (nn G),H.pos]
  · have hh' : 2 ≤ s := by
      by_contra! hlt
      have : b = 0 := ramp_lo (by linarith)
      linarith [H.pos]
    have hg : 0 ≤ height G := radial_height H hn hx hr ht' hh'
    apply le_trans _ ((le_abs_self _).trans (height_le _))
    rw [← dot_up,dot_comm,dot_add,dot_scale,dot_scale,dot_comm _ (up4 ι),dot_up,
      dot_comm _ (up4 ι),dot_up,height_sub,top_height]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') hg]

end
end Geo
end PcpForPpad
