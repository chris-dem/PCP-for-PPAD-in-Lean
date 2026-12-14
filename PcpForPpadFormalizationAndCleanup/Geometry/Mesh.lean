import PcpForPpadFormalizationAndCleanup.Geometry.Access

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
abbrev Index (n : ℕ) := Fin 10 × Fin (n+1)

/-- Auxiliary. -/
def grid {n : ℕ} (i : Fin (n+1)) : ℝ := (i.val : ℝ)/n

/-- Auxiliary. -/
def Reserve.atGrid (R : Reserve k) (E : Word k → ι → Bool) (a : ℝ) {n : ℕ} (j : Index n) :=
  R.draw E a j.1 (grid j.2)

/-- Auxiliary. -/
def score (x : Base ι) (p : Frame ι) := baseNorm (x-p.1)^2

variable {n : ℕ} {R : Reserve k} {η : ℝ}

lemma grid_mem (hn : 0 < n) (i : Fin (n+1)) : grid i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold grid; positivity,(div_le_one (by positivity : 0 < (n:ℝ))).mpr
    (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

lemma grid_close (hn : 0 < n) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ i : Fin (n+1), |grid i - t| ≤ 1 / (2*n) := by
  obtain ⟨i,hi,he⟩ := roundMesh_eq_nat hn ht
  exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,by simpa [he,grid] using abs_roundMesh_sub_le hn t⟩

lemma squared_change {y z : Base ι} (hx : baseNorm (x-y) ≤ 6) (hz : baseNorm (x-z) ≤ 6) :
    baseNorm (x-y)^2 ≤ baseNorm (x-z)^2 + 12 * baseNorm (y-z) := by
  have H := triangle x z y
  rw [swap z y] at H
  nlinarith only [mul_le_mul_of_nonneg_right (show baseNorm (x-y)-baseNorm (x-z) ≤
    baseNorm (y-z) by linarith) (add_nonneg (nn (x-y)) (nn (x-z))),
    mul_le_mul_of_nonneg_left (add_le_add hx hz) (nn (y-z))]

lemma arm_motion {u v : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hy : baseNorm y ≤ 2) :
    baseNorm ((a*(u^2-v^2)) • y) ≤ 4 * |u-v| := by
  rw [scale,sq_sub_sq,abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (add_nonneg hu.1 hv.1)]
  have he : a*(u+v)*baseNorm y ≤ 4 := by
    have hh := mul_le_mul ha.2 (add_le_add hu.2 hv.2) (add_nonneg hu.1 hv.1) zero_le_one
    nlinarith [mul_le_mul hh hy (nn y) (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_left he (abs_nonneg (u-v))]

variable [Nonempty ι]

lemma speed (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (he : e.valid g) (hf : f.valid g) (ht : t ∈ Set.Icc (0:ℝ) 1) (hs' : s ∈ Set.Icc (0:ℝ) 1) :
    baseNorm ((piece E a (e,f) t).1 - (piece E a (e,f) s).1) ≤ 8*|t-s| := by
  have he' := (length_bounds h hs he).2
  have hf' := (length_bounds h hs hf).2
  unfold piece
  split
  · have hm : |1-a-lo a e| ≤ 1 := by
      unfold lo; split <;> rw [abs_le] <;> constructor <;> linarith [H.trim,H.allowed]
    simp only [line,point,mix]
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    rw [scale,show (1-t)*lo a e + t*(1-a) - ((1-s)*lo a e + s*(1-a)) =
      (t-s)*(1-a-lo a e) by ring,abs_mul]
    have K := mul_le_mul hm he' (nn _) zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left K (abs_nonneg (t-s)),abs_nonneg (t-s)]
  · have ha : a ∈ Set.Icc (0:ℝ) 1 := ⟨H.trim.le,by linarith [H.allowed]⟩
    have h₁ := arm_motion ha ht hs' hf'
    have h₂ := arm_motion ha (u := 1-t) (v := 1-s)
      ⟨by linarith [ht.2],by linarith [ht.1]⟩ ⟨by linarith [hs'.2],by linarith [hs'.1]⟩ he'
    rw [show 1-t-(1-s) = -(t-s) by ring,abs_neg] at h₂
    rw [show (arc E a e f t).1 - (arc E a e f s).1 =
      (a*(t^2-s^2)) • dir E f - (a*((1-t)^2-(1-s)^2)) • dir E e by simp only [arc]; module]
    apply (triangle _ 0 _).trans
    rw [swap 0,sub_zero,sub_zero]
    linarith

/-- Paper: `lem:mesh`.

[Final Version, Finite minimization, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
theorem mesh_cover (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hr : R.ok g E x τ) (hx : inCube x) (hp : p ∈ curve g E a)
    (hz : baseNorm (x-p.1) ≤ 4*τ) (hn : 0 < n) (hmesh : 96*(1/(2*(n:ℝ))) ≤ η) :
    ∃ i : Index n, active R.out R.inc R.turn i.1 ∧ score x (R.atGrid E a i) ≤ score x p + η := by
  obtain ⟨j,hj,t,ht,rfl⟩ := coverage h H hr hp hz
  obtain ⟨i,hi⟩ := grid_close hn ht
  refine ⟨(j,i),hj,?_⟩
  have hg := draw_mem H hr hj (grid_mem hn i)
  have hc := squared_change (diameter hx (curve_cube H hg)) (diameter hx (curve_cube H hp))
  obtain ⟨he,hf,_⟩ := slot_valid hr hj
  have hb : baseNorm ((R.draw E a j (grid i)).1 - (R.draw E a j t).1) ≤ 8*|grid i-t| :=
    speed h hs H he hf (grid_mem hn i) ht
  change baseNorm (x-(R.draw E a j (grid i)).1)^2 ≤ baseNorm (x-(R.draw E a j t).1)^2 + η
  linarith

/-- Auxiliary. The vertical guarantees a live alternative for every Boolean transcript. -/
def enabled (o i j : Bool) (n : ℕ) := (univ : Finset (Index n)).filter
  (fun r => active o i j r.1)

omit [Nonempty ι] in
lemma enabled_nonempty (o i j : Bool) (n : ℕ) : (enabled o i j n).Nonempty :=
  ⟨(8,0),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

/-- Paper: `lem:mesh`.

[Final Version, Finite minimization, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
def select (o i j : Bool) (v : Index n → ℝ) :=
  ((enabled o i j n).exists_min_image v (enabled_nonempty o i j n)).choose

omit [Nonempty ι] in
lemma selected (o i j : Bool) (v : Index n → ℝ) :
    active o i j (select o i j v).1 ∧
    ∀ r : Index n, active o i j r.1 → v (select o i j v) ≤ v r := by
  obtain ⟨hr,hm⟩ := ((enabled o i j n).exists_min_image v (enabled_nonempty o i j n)).choose_spec
  exact ⟨(mem_filter.mp hr).2,fun r h => hm r (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

/-- Paper: `lem:mesh`.

[Final Version, Finite minimization, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
theorem selection (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hr : R.ok g E x τ) (hx : inCube x) (hp : p ∈ curve g E a)
    (hz : baseNorm (x-p.1) ≤ 4*τ) (hn : 0 < n) (hmesh : 96*(1/(2*(n:ℝ))) ≤ η)
    (v : Index n → ℝ)
    (hv : ∀ i, active R.out R.inc R.turn i.1 → |v i - score x (R.atGrid E a i)| ≤ η) :
    score x (R.atGrid E a (select R.out R.inc R.turn v)) ≤ score x p + 3*η := by
  obtain ⟨j,hj,he⟩ := mesh_cover h hs H hr hx hp hz hn hmesh
  obtain ⟨hi,hmin⟩ := selected R.out R.inc R.turn v
  linarith [(abs_le.mp (hv _ hi)).1,(abs_le.mp (hv j hj)).2,hmin j hj]

end
end Geo
end PcpForPpad
