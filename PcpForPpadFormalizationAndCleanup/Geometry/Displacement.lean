import PcpForPpadFormalizationAndCleanup.Geometry.Clipping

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

variable {β : ℝ}

lemma pole_cube (g : PathData k) (E : Word k → ι → Bool) (hs : s ∈ Set.Icc (0:ℝ) 2) :
    inCube (pole g E s) := by
  intro i
  rw [entry_box]
  split
  · exact ⟨by linarith [hs.1],hs.2⟩
  · obtain ⟨h₁,h₂⟩ := low_embed E (entry g).finish rfl i
    exact ⟨by linarith,by linarith⟩

lemma high_back (s : ℝ) (hh : 1 ≤ height x) : back s (height x) = 0 := by
  rw [back,ramp_lo (by linarith : 2-2*height x ≤ 0),min_eq_right (ramp_mem _).1]

variable [Nonempty ι]

lemma high_step (H : Scales d a τ) (hx : inCube x) (hh : 1 ≤ height x)
    (hb : β ∈ Set.Ioc (0:ℝ) τ) (s : ℝ) :
    inCube (x + β • radial τ s (height x) (pole g E (height x)-x) ((-2:ℝ) • up4 ι)) := by
  let z := height x - 2*τ*ramp (1-s)
  have hz : z ∈ Set.Icc (0:ℝ) 2 := by
    obtain ⟨hr,hr'⟩ := ramp_mem (1-s)
    unfold z
    constructor <;> nlinarith [cube_height hx,H.radius,H.small.1,H.small.2]
  have hw : β/τ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hb.1.le H.radius.le,(div_le_one H.radius).mpr hb.2⟩
  rw [radial,high_back _ hh,sub_zero,sub_zero]
  have he : pole g E z - x = τ • (ramp (1-s) • ((-2:ℝ) • up4 ι)) +
      (pole g E (height x)-x) := by unfold z pole; module
  have K := step_cube hx (pole_cube g E hz) hw
  rw [he,smul_add,smul_smul,div_mul_cancel₀ _ H.radius.ne'] at K
  rw [smul_add,smul_smul β (1/τ),show β*(1/τ) = β/τ by ring]
  exact K

lemma high_bound (H : Scales d a τ) (hh : 1 ≤ height x)
    (z : Base ι) (hz : z = pole g E (height x)) :
    τ/2 ≤ baseNorm (formula τ x (top g E) (z,(-2:ℝ) • up4 ι)) := by
  let n := z-x
  let s := baseNorm (x-z)/τ
  let b := ramp (s-2)
  let c := ramp (1-s)
  have hu : baseNorm (up4 ι) = 1 := by
    have H' : baseNorm (up4 ι)^2 = 1 := by rw [← dot_self,dot_up]; simp [height,block,up4]
    nlinarith [nn (up4 ι)]
  have ho : dot (up4 ι) n = 0 := by rw [dot_up]; simp [n,hz,height_sub,pole_height]
  have eq : formula τ x (top g E) (z,(-2:ℝ) • up4 ι) =
      ((1-b)*c*(-2)+b*(2-height x)) • up4 ι + ((1-b)*(1/τ)+b) • n := by
    have ht : top g E-x = (2-height x) • up4 ι + n := by unfold n; rw [hz,pole]; abel
    change blend b (radial τ s (height x) n ((-2:ℝ) • up4 ι)) (top g E-x) = _
    rw [ht,blend,radial,high_back s hh,sub_zero,sub_zero]
    unfold c
    module
  rw [eq]
  obtain ⟨h₁,h₂⟩ := pair_bounds ho ((1-b)*c*(-2)+b*(2-height x)) ((1-b)*(1/τ)+b)
  rcases le_total (baseNorm (x-z)) (τ/2) with hr | hr
  · have hs : s ≤ 1/2 := (div_le_iff₀ H.radius).mpr (by linarith)
    have hb : b = 0 := ramp_lo (by linarith)
    have hc : 1/2 ≤ c := le_max_of_le_right (le_min (by norm_num) (by linarith))
    rw [hb,hu] at h₁
    rw [hb]
    apply le_trans _ h₁
    rw [mul_one]
    apply le_trans _ (neg_le_abs _)
    linarith [H.small.1,H.small.2]
  · have hτ : 1 ≤ 1/τ := (le_div_iff₀ H.radius).mpr (by linarith [H.small.1,H.small.2])
    have h' : 1 ≤ |(1-b)*(1/τ)+b| := by
      apply le_trans _ (le_abs_self _)
      nlinarith [mul_nonneg (sub_nonneg.mpr (show b ≤ 1 from (ramp_mem _).2)) (sub_nonneg.mpr hτ)]
    have hr' : τ/2 ≤ baseNorm n := by unfold n; rw [swap]; exact hr
    nlinarith [mul_le_mul_of_nonneg_right h' (nn n)]

/-- Paper: `lem:vertical`.

[Final Version, The source vertical, p. 20](../../paper/PCP-for-PPAD-final.pdf#page=20) -/
theorem upper_face (H : Scales d a τ) (hn : nearest (curve g E a) x p)
    (hx : inCube x) (hh : 1 ≤ height x) (hr : baseNorm (x-p.1) ≤ 4*τ)
    (hb : β ∈ Set.Ioc (0:ℝ) τ) :
    τ/2 * β ≤ baseNorm (clipE (-1) 2 (x+β • formula τ x (top g E) p)-x) := by
  rw [vertical H hn hx (by linarith) hr]
  have K : inCube (x + β • formula τ x (top g E) (pole g E (height x),(-2:ℝ) • up4 ι)) := by
    dsimp only [formula]
    rw [step_blend]
    exact blend_cube (high_step H hx hh hb _) (step_cube hx (top_cube g E) (H.step hb)) (ramp_mem _)
  rw [intact _ _ hb.1 K,mul_comm (τ/2)]
  exact mul_le_mul_of_nonneg_left (high_bound H hh _ rfl) hb.1.le

/-- Paper: `thm:field-step`.

[Final Version, Uniform displacement, p. 21](../../paper/PCP-for-PPAD-final.pdf#page=21) -/
theorem displacement (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hn : nearest (curve g E a) x p) (hx : inCube x)
    (hf : FarFromEndpoints g.endpoint (endpoint g E a) τ x) (hb : β ∈ Set.Ioc (0:ℝ) τ) :
    τ/2 * β ≤ baseNorm (clipE (-1) 2 (x+β • formula τ x (top g E) p)-x) := by
  rcases le_total (3*τ) (baseNorm (x-p.1)) with hr | hr
  · rw [default_formula H.radius hr,intact _ _ hb.1 (step_cube hx (top_cube g E) (H.step hb)),
      mul_comm (τ/2),swap]
    apply mul_le_mul_of_nonneg_left _ hb.1.le
    have ht : line E (entry g) 0 ∈ curve g E a :=
      line_mem (entry_valid g) ⟨le_rfl,by linarith [H.allowed]⟩
    have K : baseNorm (x-p.1) ≤ baseNorm (x-top g E) := hn.2 (line E (entry g) 0) ht
    linarith [H.radius]
  have hr' : baseNorm (x-p.1) ≤ 4*τ := by linarith [H.radius]
  rcases le_total (height x) 1 with hh | hh
  · let v := formula τ x (top g E) p
    have ht := triangle (x + β • v) (clipE (-1) 2 (x + β • v)) x
    rw [add_sub_cancel_left,scale,abs_of_pos hb.1] at ht
    have loss := tube_loss h hs H hn hx hh hr' hb
    have bound := raw_bound h hs H hn hx hr' hf hh
    change d/64 ≤ baseNorm v at bound
    have he : τ/2 + 4*baseNorm (x-p.1) ≤ d/64 := by linarith [H.small.2,H.gap,H.trim]
    change τ/2*β ≤ baseNorm (clipE (-1) 2 (x + β • v)-x)
    change baseNorm ((x + β • v)-clipE (-1) 2 (x + β • v)) ≤ _ at loss
    nlinarith only [loss,ht,mul_le_mul_of_nonneg_left (he.trans bound) hb.1.le]
  · exact upper_face H hn hx hh hr' hb

end
end Geo
end PcpForPpad
