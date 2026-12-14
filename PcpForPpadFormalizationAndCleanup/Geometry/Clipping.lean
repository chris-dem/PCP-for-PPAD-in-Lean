import PcpForPpadFormalizationAndCleanup.Geometry.Radial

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

variable {β : ℝ} {z : Base ι}

lemma convex_step {x y t l r : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc l r)
    (hy : y ∈ Set.Icc l r) : x + t*(y-x) ∈ Set.Icc l r := by
  constructor
  · nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hy.1),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.1)]
  · nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hy.2),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.2)]

lemma step_cube (hx : inCube x) (hz : inCube z) (hb : β ∈ Set.Icc (0:ℝ) 1) :
    inCube (x + β • (z-x)) := fun i => convex_step hb (hx i) (hz i)

lemma blend_cube (hx : inCube x) (hy : inCube y) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    inCube (blend t x y) := by
  rw [show blend t x y = x + t • (y-x) by unfold blend; module]
  exact step_cube hx hy ht

lemma step_blend (x u v : Base ι) (β b : ℝ) :
    x + β • blend b u v = blend b (x+β • u) (x+β • v) := by unfold blend; module

lemma Scales.step (H : Scales d a τ) (hb : β ∈ Set.Ioc (0:ℝ) τ) : β ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hb.1.le,by linarith [hb.2,H.small.1,H.small.2]⟩

lemma clip_fixed {I : Type} [Fintype I] {x : EuclideanSpace ℝ I} (hx : inCube x) : clipE (-1) 2 x = x := by
  ext i
  exact (congrArg (max (-1:ℝ)) (min_eq_right (hx i).2)).trans (max_eq_right (hx i).1)

lemma clip_loss {x y r z : ℝ} (hy : y ∈ Set.Icc (-1:ℝ) 2)
    (hr : |r-y| ≤ 2*β) (hβ : 0 ≤ β)
    (h : |x-z| ≤ 1/2 → r ∈ Set.Icc (-1:ℝ) 2) :
    |r - clipR (-1) 2 r| ≤ 4*β*|x-z| := by
  by_cases hh : |x-z| ≤ 1/2
  · rw [clipR,min_eq_right (h hh).2,max_eq_right (h hh).1,sub_self,abs_zero]
    positivity
  have K : |r - clipR (-1) 2 r| ≤ |r-y| := by
    unfold clipR
    rw [abs_le]
    constructor
    · have h' := (abs_le.mp (le_refl |r-y|)).1
      rw [le_sub_iff_add_le,← le_sub_iff_add_le']
      apply max_le
      · linarith [hy.1]
      · linarith [min_le_right (2:ℝ) r,abs_nonneg (r-y)]
    · have h' := (abs_le.mp (le_refl |r-y|)).2
      rw [sub_le_comm]
      apply le_max_of_le_right
      exact le_min (by linarith [hy.2]) (by linarith [abs_nonneg (r-y)])
  nlinarith

lemma loss_scalar {x z b w T y : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 2)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 2)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hw : β*w ∈ Set.Icc (0:ℝ) 1)
    (hT : |T| ≤ 2) (hβ : β ∈ Set.Icc (0:ℝ) (1/4)) :
    let r := mix b (x + β*(T+w*(z-x))) y
    |r-clipR (-1) 2 r| ≤ 4*β*|x-z| := by
  let v := x + β*w*(z-x)
  have hc : ∀ u ∈ Set.Icc (-1:ℝ) 2, mix b u y ∈ Set.Icc (-1:ℝ) 2 :=
    fun u hu => by rw [show mix b u y = u+b*(y-u) by unfold mix; ring]; exact convex_step hb hu hy
  have ht : |β*T| ≤ 2*β := by rw [abs_mul,abs_of_nonneg hβ.1]; nlinarith [hβ.1]
  apply clip_loss (hc v (convex_step hw hx ⟨by linarith [hz.1],by linarith [hz.2]⟩)) _ hβ.1
  · intro hn
    apply hc
    obtain ⟨h₁,h₂⟩ := abs_le.mp hn
    have hh := convex_step (x := x) (y := z) (l := -1/2) (r := 3/2) hw
      ⟨by linarith [hz.1],by linarith [hz.2]⟩ ⟨by linarith [hz.1],by linarith [hz.2]⟩
    constructor <;> linarith [hh.1,hh.2,(abs_le.mp ht).1,(abs_le.mp ht).2,hβ.2]
  · rw [show mix b (x+β*(T+w*(z-x))) y - mix b v y = (1-b)*(β*T) by unfold mix v; ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2)]
    nlinarith [mul_nonneg hb.1 (abs_nonneg (β*T))]

lemma intact (x v : Base ι) (hb : 0 < β) (hh : inCube (x+β • v)) :
    baseNorm (clipE (-1) 2 (x+β • v)-x) = β * baseNorm v := by
  rw [clip_fixed hh,add_sub_cancel_left,scale,abs_of_pos hb]

variable [Nonempty ι]

/-- Paper: `lem:clip-tube`.

[Final Version, Clipping loss, p. 21](../../paper/PCP-for-PPAD-final.pdf#page=21) -/
theorem tube_loss (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hn : nearest (curve g E a) x p) (hx : inCube x) (hh : height x ≤ 1)
    (hr : baseNorm (x-p.1) ≤ 4*τ) (hb : β ∈ Set.Ioc (0:ℝ) τ) :
    let y := x + β • formula τ x (top g E) p
    baseNorm (y-clipE (-1) 2 y) ≤ 4*β*baseNorm (x-p.1) := by
  intro y
  let s := baseNorm (x-p.1)/τ
  obtain ⟨hc,hw⟩ := weight H.radius s (height x)
  have hw' : β*((1-back s (height x))/τ) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg hb.1.le hw.1,(mul_le_mul hb.2 hw.2 hw.1 H.radius.le).trans ?_⟩
    rw [mul_one_div,div_self H.radius.ne']
  rw [← abs_of_pos (by linarith [hb.1] : 0 < 4*β),← scale]
  apply norm_mono
  intro i
  rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by linarith [hb.1] : 0 < 4*β)]
  have ht : |(ramp (1-s)-back s (height x))*p.2 i| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hc ((direction h hs hn.1).2.1 i) (abs_nonneg _) zero_le_one).trans (by norm_num)
  dsimp only [y,formula]
  rw [step_blend]
  simp only [blend,radial,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,clipE]
  exact loss_scalar (hx i) (inner_box H hn hx hh hr i)
    (step_cube hx (top_cube g E) (H.step hb) i) (ramp_mem _) hw' ht
    ⟨hb.1.le,by linarith [H.small.1,H.small.2,hb.2]⟩

end
end Geo
end PcpForPpad
