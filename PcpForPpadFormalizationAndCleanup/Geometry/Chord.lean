import PcpForPpadFormalizationAndCleanup.Geometry.Local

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

/-- Auxiliary. Distances along the two arms. Slack is allowed at just one end. -/
def arms (a t u v : ℝ) :=
  t ∈ Set.Icc (0:ℝ) 1 ∧ a*(1-t)^2 ≤ u ∧ a*t^2 ≤ v ∧
  t*(u-a*(1-t)^2) = 0 ∧ (1-t)*(v-a*t^2) = 0

lemma chart (hc : e.finish = f.start) (hp : window E a e f p) :
    ∃ t u v, arms a t u v ∧
      p.1 = embed E e.finish - u • dir E e + v • dir E f ∧
      p.2 = (1-t) • dir E e + t • dir E f := by
  rcases hp with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
  · refine ⟨0,1-t,0,by simp [arms]; linarith,?_,by simp [line]⟩
    simp only [line,point,dir]
    module
  · exact ⟨1,0,t,by simp [arms,ht],by simp [line,point,hc],by simp [line]⟩
  · exact ⟨t,a*(1-t)^2,a*t^2,by simp [arms,ht],rfl,rfl⟩

lemma rem_lower {u v w z : ℝ} (ht : arms a t u v) (hs : arms a s w z) :
    a*(s-t)^2 ≤ (z-v)-t*((u-w)+(z-v)) := by
  obtain ⟨⟨ht,ht'⟩,_,_,hl,hr⟩ := ht
  nlinarith only [hl,hr,mul_nonneg ht (sub_nonneg.mpr hs.2.1),
    mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hs.2.2.1)]

lemma rem_bounds {u v w z : ℝ} (ha : 0 < a) (ht : arms a t u v) (hs : arms a s w z)
    {A B : ℝ} (hA : A = u-w) (hB : B = z-v) :
    0 ≤ B-t*(A+B) ∧ a*(B-t*(A+B)) ≤ (A+B)^2 ∧ |a*(s-t)| ≤ |A+B| := by
  subst A B
  have lp := rem_lower ht hs
  have lq := rem_lower hs ht
  have l : 0 ≤ z-v-t*(u-w+(z-v)) := (mul_nonneg ha.le (sq_nonneg _)).trans lp
  have k := mul_le_mul_of_nonneg_left lp ha.le
  have j := mul_le_mul_of_nonneg_left lq ha.le
  have hh := sq_nonneg (a*(s-t)-(u-w+(z-v)))
  refine ⟨l,?_,?_⟩
  · nlinarith only [k,j,hh,sq_nonneg (a*(s-t))]
  · rw [← sq_le_sq]
    nlinarith only [k,j,hh,sq_nonneg (a*(s-t))]

lemma axes {U V : Base ι} (hu : d ≤ baseNorm U) (hv : d ≤ baseNorm V)
    (ho : dot U V = 0) (A B : ℝ) :
    d * (|A|+|B|) ≤ 2 * baseNorm (A • U + B • V) := by
  have h : baseNorm (A • U + B • V)^2 =
      baseNorm (A • U)^2 + baseNorm (B • V)^2 := by
    rw [sq_add,dot_scale,dot_comm,dot_scale,dot_comm V,ho]; ring
  have hx : baseNorm (A • U) ≤ baseNorm (A • U + B • V) :=
    le_of_sq_le_sq (by rw [h]; exact le_add_of_nonneg_right (sq_nonneg _)) (nn _)
  have hy : baseNorm (B • V) ≤ baseNorm (A • U + B • V) :=
    le_of_sq_le_sq (by rw [h]; exact le_add_of_nonneg_left (sq_nonneg _)) (nn _)
  rw [scale] at hx hy
  nlinarith only [hx,hy,mul_le_mul_of_nonneg_left hu (abs_nonneg A),
    mul_le_mul_of_nonneg_left hv (abs_nonneg B)]

/-- Auxiliary. One estimate controls reach and two control individual components. -/
def control (a d : ℝ) (p q : Frame ι) :=
  (∀ w, dot p.2 w = 0 →
    a*d^2*|dot (q.1-p.1) w| ≤ 16 * baseNorm (q.1-p.1)^2 * baseNorm w) ∧
  (∀ i, d*|q.1 i-p.1 i| ≤ 4*baseNorm (q.1-p.1)) ∧
  (∀ i, a*d*|q.2 i-p.2 i| ≤ 8*baseNorm (q.1-p.1))

lemma combo_bound {U V : Base ι} (hu : ∀ i, |U i| ≤ 2) (hv : ∀ i, |V i| ≤ 2)
    (A B : ℝ) (i : Fin 4 × ι) : |(A • U + B • V) i| ≤ 2*(|A|+|B|) := by
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  nlinarith only [mul_le_mul_of_nonneg_left (hu i) (abs_nonneg A),
    mul_le_mul_of_nonneg_left (hv i) (abs_nonneg B)]

variable [Nonempty ι]

lemma window_bounds (h : Regular g) (hs : Separated g E d) (ha : 0 < a)
    (he : e.valid g) (hf : f.valid g) (hc : e.finish = f.start)
    (hp : window E a e f p) (hq : window E a e f q) : control a d p q := by
  obtain ⟨t,u,v,ht,hp,ht'⟩ := chart hc hp
  obtain ⟨s,w,z,hs',hq,hs''⟩ := chart hc hq
  let A := u-w
  let B := z-v
  let U := dir E e
  let V := dir E f
  have eq : q.1-p.1 = A • U + B • V := by rw [hp,hq]; unfold A B U V; module
  have hx := axes (length_bounds h hs he).1 (length_bounds h hs hf).1
    (orthogonal he hf (.inl hc)) A B
  rw [← eq] at hx
  obtain ⟨hr,hr',hd⟩ := rem_bounds ha ht hs' (A := A) (B := B) rfl rfl
  have hsum : d * |A+B| ≤ 2 * baseNorm (q.1-p.1) :=
    (mul_le_mul_of_nonneg_left (abs_add_le A B) hs.1.le).trans hx
  refine ⟨?_,?_,?_⟩
  · intro y hy
    have H : dot (q.1-p.1) y = (B-t*(A+B)) * dot (V-U) y := by
      rw [eq,dot_add,dot_scale,dot_scale,dot_sub]
      change dot p.2 y = 0 at hy
      rw [ht',dot_add,dot_scale,dot_scale] at hy
      change (1-t)*dot U y + t*dot V y = 0 at hy
      linear_combination (A+B)*hy
    have hk : baseNorm (V-U) ≤ 4 := by
      apply (triangle _ 0 _).trans
      rw [swap 0,sub_zero,sub_zero]
      exact add_le_add (length_bounds h hs hf).2 (length_bounds h hs he).2 |>.trans (by norm_num)
    have hw := (dot_le (V-U) y).trans (mul_le_mul_of_nonneg_right hk (nn y))
    have hj : a*d^2*(B-t*(A+B)) ≤ 4 * baseNorm (q.1-p.1)^2 := by
      have hh := pow_le_pow_left₀ (mul_nonneg hs.1.le (abs_nonneg _)) hsum 2
      rw [mul_pow,sq_abs] at hh
      nlinarith only [hh,mul_le_mul_of_nonneg_left hr' (sq_nonneg d)]
    rw [H,abs_mul,abs_of_nonneg hr,← mul_assoc]
    exact (mul_le_mul hj hw (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
  · intro i
    have H := combo_bound (coord E e) (coord E f) A B i
    rw [← eq,PiLp.sub_apply] at H
    linarith [mul_le_mul_of_nonneg_left H hs.1.le]
  · intro i
    have H := combo_bound (coord E e) (coord E f) (-(s-t)) (s-t) i
    rw [abs_neg,show (-(s-t)) • dir E e + (s-t) • dir E f = q.2-p.2 by
      rw [ht',hs'']; module,PiLp.sub_apply] at H
    rw [abs_mul,abs_of_pos ha] at hd
    nlinarith only [mul_le_mul_of_nonneg_left H (mul_pos ha hs.1).le,
      (mul_le_mul_of_nonneg_left hd hs.1.le).trans hsum]

/-- Paper: `lem:local-chain`.

[Final Version, Local chains, p. 20](../../paper/PCP-for-PPAD-final.pdf#page=20) -/
theorem chord (h : Regular g) (hs : Separated g E d) (ha : 0 < a)
    (hp : p ∈ curve g E a) (hq : q ∈ curve g E a)
    (hz : 8*a + baseNorm (p.1-q.1) < d/3) : control a d p q := by
  rcases local_chain h hs ha.le hp hq hz with ⟨e,t,s,he,rfl,rfl⟩ | ⟨e,f,he,hf,hc,hw,hw'⟩
  · have eq : (line E e s).1 - (line E e t).1 = (s-t) • dir E e := by
      simp only [line,point]; module
    refine ⟨?_,?_,?_⟩
    · intro w hw
      change dot (dir E e) w = 0 at hw
      rw [eq,dot_scale,hw,mul_zero,abs_zero,mul_zero]
      exact mul_nonneg (by positivity) (nn w)
    · intro i
      rw [← PiLp.sub_apply,eq,scale,PiLp.smul_apply,smul_eq_mul,abs_mul]
      have hv := (length_bounds h hs he).1
      nlinarith only [mul_le_mul_of_nonneg_left (coord E e i) (mul_nonneg hs.1.le (abs_nonneg (s-t))),
        mul_le_mul_of_nonneg_left hv (abs_nonneg (s-t)),mul_nonneg hs.1.le (abs_nonneg (s-t))]
    · intro i
      simp only [line,sub_self,abs_zero,mul_zero]
      exact mul_nonneg (by norm_num) (nn _)
  · exact window_bounds h hs ha he hf hc hw hw'

end
end Geo
end PcpForPpad
