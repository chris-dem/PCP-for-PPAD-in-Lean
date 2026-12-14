import PcpForPpadFormalizationAndCleanup.Geometry.Displacement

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

open Filter Topology

/-- Auxiliary. -/
def project (g : PathData k) (E : Word k → ι → Bool) (a : ℝ) (x : Base ι) :=
  if ha : a ≤ 1/2 then (project_exists g E ha x).choose else (0,0)

lemma projected (g : PathData k) (E : Word k → ι → Bool) (H : Scales d a τ) (x : Base ι) :
    nearest (curve g E a) x (project g E a x) := by
  simp only [project,H.allowed.le,dite_true]
  exact (project_exists g E H.allowed.le x).choose_spec

/-- Paper: `thm:geometry`.

[Final Version, Encoded path field, p. 21](../../paper/PCP-for-PPAD-final.pdf#page=21) -/
def field (g : PathData k) (E : Word k → ι → Bool) (a τ : ℝ) (x : Base ι) :=
  formula τ x (top g E) (project g E a x)

/-- Auxiliary. -/
def bound (τ : ℝ) := ⌈5 + 3/τ⌉₊ + 1

lemma base_ball (x : Base ι) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, baseNorm (x-y) < r := by
  have hh : Continuous (fun y => baseNorm (x-y)) :=
    continuous_base.comp (continuous_const.sub continuous_id)
  exact hh.continuousAt.eventually (gt_mem_nhds (by simpa [norm_scale] using hr))

lemma nearest_continuous {C : Set (Frame ι)} (hc : IsCompact C)
    (P : Base ι → Frame ι) (hn : ∀ y, nearest C y (P y))
    (hu : ∀ p, nearest C x p → P x = p) : ContinuousAt P x := by
  apply tendsto_nhds.mpr
  intro U hU hpx
  by_cases h : (C \ U).Nonempty
  · obtain ⟨p,hp,hmin⟩ := (hc.diff hU).exists_isMinOn h
      ((continuous_base.comp (continuous_const.sub continuous_fst)).continuousOn :
       ContinuousOn (fun p : Frame ι => baseNorm (x-p.1)) _)
    have hg : baseNorm (x-(P x).1) < baseNorm (x-p.1) := by
      apply lt_of_le_of_ne ((hn x).2 p hp.1)
      intro eq
      have hh := hu p ⟨hp.1,fun q hq => eq.symm.trans_le ((hn x).2 q hq)⟩
      exact hp.2 (hh ▸ hpx)
    filter_upwards [base_ball x (show 0 < (baseNorm (x-p.1)-baseNorm (x-(P x).1))/2 by linarith)]
      with y hy
    change P y ∈ U
    by_contra h'
    have hh : baseNorm (x-p.1) ≤ baseNorm (x-(P y).1) := hmin ⟨(hn y).1,h'⟩
    linarith [triangle x y (P y).1,triangle y x (P x).1,swap x y,(hn y).2 _ (hn x).1]
  · exact Eventually.of_forall fun y => by
      exact of_not_not fun h' => h ⟨P y,(hn y).1,h'⟩

lemma continuous_height : Continuous (height (ι := ι)) := by
  unfold height block
  simp only [Fintype.expect_eq_sum_div_card]
  fun_prop

lemma continuous_formula (τ : ℝ) (z : Base ι) :
    Continuous (fun r : Base ι × Frame ι => formula τ r.1 z r.2) := by
  have hn := continuous_base (ι := ι)
  have hh := continuous_height (ι := ι)
  unfold formula radial blend back ramp
  fun_prop

lemma abs_mix {b u v M : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |mix b u v| ≤ M := by
  rw [mix]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg (sub_nonneg.mpr hb.2)]
  nlinarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hb.2),
    mul_le_mul_of_nonneg_left hv hb.1]

variable [Nonempty ι]

lemma bounded (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hx : inCube x) (hp : p ∈ curve g E a) (i : Fin 4 × ι) :
    |formula τ x (top g E) p i| ≤ (bound τ : ℝ) - 1 := by
  let s := baseNorm (x-p.1)/τ
  obtain ⟨hc,hw⟩ := weight H.radius s (height x)
  have hb : 5 + 3/τ ≤ (bound τ : ℝ) - 1 := by
    unfold bound
    push_cast
    linarith [Nat.le_ceil (5 + 3/τ)]
  apply le_trans _ hb
  apply abs_mix (ramp_mem (s-2)) (u := radial τ s (height x) (p.1-x) p.2 i) (v := (top g E-x) i)
  · simp only [radial,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hw.1]
    have h₁ := mul_le_mul hc ((direction h hs hp).2.1 i) (abs_nonneg _) zero_le_one
    have h₂ := mul_le_mul hw.2 (cube_diff (curve_cube H hp) hx i) (abs_nonneg _)
      (div_nonneg zero_le_one H.radius.le)
    rw [show 1/τ*3 = 3/τ by ring] at h₂
    linarith
  · linarith [cube_diff (top_cube g E) hx i,div_nonneg (by norm_num : (0:ℝ) ≤ 3) H.radius.le]

/-- Paper: `thm:geometry`.

[Final Version, Encoded path field, p. 21](../../paper/PCP-for-PPAD-final.pdf#page=21) -/
theorem continuous_field (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hx : inCube x) (hf : FarFromEndpoints g.endpoint (endpoint g E a) τ x) :
    ContinuousAt (field g E a τ) x := by
  let P := project g E a
  have hn : ∀ y, nearest (curve g E a) y (P y) := projected g E H
  by_cases hr : baseNorm (x-(P x).1) ≤ 4*τ
  · have hc : ContinuousAt P x := nearest_continuous (compact_curve g E a) P hn
      (fun _ => unique h hs H (hn x) (perpendicular h H (hn x) hx hr hf) hr)
    have hh : ContinuousAt (fun y => (y,P y)) x := continuousAt_id.prodMk_nhds hc
    exact (continuous_formula τ (top g E)).continuousAt.comp (f := fun y => (y,P y)) hh
  · apply (continuous_const.sub continuous_id : Continuous (fun y => top g E-y)).continuousAt.congr
    filter_upwards [base_ball x H.radius] with y hy
    exact (default_formula H.radius (p := P y) (x := y)
      (by linarith [(hn x).2 _ (hn y).1,triangle x y (P y).1])).symm

/-- Paper: `thm:geometry`.

[Final Version, Encoded path field, p. 21](../../paper/PCP-for-PPAD-final.pdf#page=21) -/
theorem geometry (h : Regular g) (hs : Separated g E d) (H : Scales d a τ) :
    (∀ u, g.endpoint u → ∀ i, endpoint g E a u (0,i) = bitR (E u i)) ∧
    (∀ x, inCube x → ∀ i, |field g E a τ x i| ≤ (bound τ : ℝ)-1) ∧
    ∀ x, inCube x → FarFromEndpoints g.endpoint (endpoint g E a) τ x →
      ContinuousAt (field g E a τ) x ∧ ∀ β ∈ Set.Ioc (0:ℝ) τ,
      τ/2 * β ≤ baseNorm (clipE (-1) 2 (x+β • field g E a τ x)-x) :=
  ⟨fun u _ => first g E a u,fun x hx => bounded h hs H hx (projected g E H x).1,
    fun x hx hf => ⟨continuous_field h hs H hx hf,
      fun _ hb => displacement h hs H (projected g E H x) hx hf hb⟩⟩

omit [Nonempty ι] [Fintype ι] in
/-- Paper: `thm:geometry`.

[Final Version, Encoded path field, p. 21](../../paper/PCP-for-PPAD-final.pdf#page=21) -/
theorem rational_scales (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ a₀ t₀ : ℚ, 0 < a₀ ∧ 0 < t₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ t₀ → Scales d a₀ τ := by
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show (0:ℝ) < d/32 by linarith)
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (show (0:ℝ) < a*d^2/512 by positivity)
  exact ⟨a,t,by exact_mod_cast ha,by exact_mod_cast ht,fun τ hτ hτ' =>
    ⟨hd,hd',ha,by linarith,hτ,by linarith⟩⟩

end
end Geo
end PcpForPpad
