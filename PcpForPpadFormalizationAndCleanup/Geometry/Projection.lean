import PcpForPpadFormalizationAndCleanup.Geometry.Normal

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

/-- Paper: `lem:projection`.

[Final Version, Nearest points, p. 20](../../paper/PCP-for-PPAD-final.pdf#page=20) -/
structure Scales (d a τ : ℝ) : Prop where
  pos : 0 < d
  unit : d ≤ 1
  trim : 0 < a
  gap : 32*a < d
  radius : 0 < τ
  reach : 512*τ ≤ a*d^2

lemma Scales.small (H : Scales d a τ) : a < 1/32 ∧ 512*τ ≤ a := by
  refine ⟨by linarith [H.gap,H.unit],H.reach.trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (show d^2 ≤ 1 by nlinarith [H.pos,H.unit]) H.trim.le]

lemma Scales.allowed (H : Scales d a τ) : a < 1/2 := by linarith [H.small.1]

/-- Auxiliary. -/
def height (x : Base ι) := 𝔼 i, block x 3 i

lemma height_sub (x y : Base ι) : height (x-y) = height x - height y := by
  simp [height,block,expect_sub_distrib]

lemma height_le [Nonempty ι] (x : Base ι) : |height x| ≤ baseNorm x :=
  le_of_sq_le_sq (by rw [sq_abs]; exact (Walk.square_mean_le (block x 3)).trans (ms_le x 3)) (nn _)

/-- Auxiliary. -/
def excess (C : Set (Frame ι)) (x : Base ι) (p : Frame ι) :=
  ∀ q ∈ C, baseNorm (q.1-p.1)^2 ≤ 2*(baseNorm (x-q.1)^2 - baseNorm (x-p.1)^2)

lemma expand_dist (x p q : Base ι) :
    baseNorm (x-q)^2 - baseNorm (x-p)^2 =
      baseNorm (q-p)^2 - 2*dot (q-p) (x-p) := by
  rw [← sub_sub_sub_cancel_right x q p,sq_sub (x-p) (q-p),dot_comm (x-p)]
  ring

lemma stable {C : Set (Frame ι)} (hp : p ∈ C) (hq : q ∈ C)
    (hx : excess C x p) (hy : excess C y q) :
    baseNorm (p.1-q.1) ≤ 2 * baseNorm (x-y) := by
  have H := hx q hq
  have K := hy p hp
  rw [expand_dist,swap q.1 p.1] at H
  rw [expand_dist] at K
  have cross : dot (q.1-p.1) (x-p.1) + dot (p.1-q.1) (y-q.1) =
      baseNorm (p.1-q.1)^2 - dot (p.1-q.1) (x-y) := by
    rw [show q.1-p.1 = (0:ℝ) • (p.1-q.1) - (p.1-q.1) by simp,dot_sub,dot_scale,
      dot_comm (p.1-q.1) (x-p.1),dot_comm (p.1-q.1) (y-q.1),dot_comm (p.1-q.1) (x-y),
      dot_sub,dot_sub,dot_sub,← dot_self,dot_sub (x := p.1)]
    ring
  have bound := (le_abs_self _).trans (dot_le (p.1-q.1) (x-y))
  nlinarith [nn (p.1-q.1),nn (x-y)]

variable [Nonempty ι]

lemma top_height (g : PathData k) (E : Word k → ι → Bool) : height (top g E) = 2 := by
  simp [height,block,top,point,entry,embed,start,bitR]

lemma tube_normal (h : Regular g) (H : Scales d a τ)
    (hn : nearest (curve g E a) x p) (hx : height x ≤ 1/2)
    (hr : baseNorm (x-p.1) ≤ 4*τ) (hf : FarFromEndpoints g.endpoint (endpoint g E a) τ x) :
    dot p.2 (x-p.1) = 0 := by
  apply normal h H.trim H.allowed hn
  · intro eq
    have hh := (abs_le.mp (height_le (x-p.1))).1
    rw [height_sub,eq,top_height] at hh
    rw [eq] at hr
    linarith [H.small.1,H.small.2]
  · intro u hu eq
    rw [eq] at hr
    linarith [hf u hu,H.radius]

/-- Paper: `lem:projection`.

[Final Version, Nearest points, p. 20](../../paper/PCP-for-PPAD-final.pdf#page=20) -/
theorem strong_excess (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hn : nearest (curve g E a) x p) (hc : dot p.2 (x-p.1) = 0)
    (hr : baseNorm (x-p.1) ≤ 4*τ) :
    excess (curve g E a) x p := by
  intro q hq
  rw [expand_dist]
  suffices 4 * |dot (q.1-p.1) (x-p.1)| ≤ baseNorm (q.1-p.1)^2 by
    linarith [le_abs_self (dot (q.1-p.1) (x-p.1))]
  by_cases hz : 4 * baseNorm (x-p.1) ≤ baseNorm (q.1-p.1)
  · nlinarith [dot_le (q.1-p.1) (x-p.1),
      mul_le_mul_of_nonneg_left hz (nn (q.1-p.1))]
  · have near : 8*a + baseNorm (p.1-q.1) < d/3 := by
      rw [swap]
      linarith [H.gap,H.small.2,H.trim]
    have K := (chord h hs H.trim hn.1 hq near).1 _ hc
    apply le_of_mul_le_mul_left _ (mul_pos H.trim (pow_pos H.pos 2))
    nlinarith only [K,mul_le_mul_of_nonneg_left
      (show 64 * baseNorm (x-p.1) ≤ a*d^2 by linarith [H.reach,H.radius])
      (sq_nonneg (baseNorm (q.1-p.1)))]

/-- Paper: `lem:projection`.

[Final Version, Nearest points, p. 20](../../paper/PCP-for-PPAD-final.pdf#page=20) -/
theorem unique (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hn : nearest (curve g E a) x p) (hc : dot p.2 (x-p.1) = 0)
    (hr : baseNorm (x-p.1) ≤ 4*τ)
    (hq : nearest (curve g E a) x q) : p = q := by
  have hh := strong_excess h hs H hn hc hr q hq.1
  have hz : baseNorm (q.1-p.1) = 0 := by
    nlinarith [hq.2 p hn.1,nn (x-q.1),nn (x-p.1)]
  have he := sub_eq_zero.mp ((norm_zero_iff _).mp hz)
  have hc := (chord h hs H.trim hn.1 hq.1 (by rw [swap,hz]; linarith [H.gap,H.trim])).2.2
  refine Prod.ext he.symm ?_
  ext i
  have hh := hc i
  rw [hz,mul_zero] at hh
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp
    (nonpos_of_mul_nonpos_right hh (mul_pos H.trim H.pos)))).symm

end
end Geo
end PcpForPpad
