import PcpForPpadFormalizationAndCleanup.Geometry.Mesh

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

/-- Auxiliary. Ordered as squared score, height, input, public top,
point component and tangent component. -/
abbrev Scalars := Fin 6 → ℝ

/-- Paper: `lem:stability`.

[Final Version, Component stability, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
def component (τ : ℝ) (v : Scalars) :=
  let s := Real.sqrt (v 0)/τ
  let u := back s (v 1)
  mix (ramp (s-2)) ((ramp (1-s)-u)*v 5 + (1-u)/τ*(v 4-v 2)) (v 3-v 2)

/-- Auxiliary. -/
def exactData (x z : Base ι) (p : Frame ι) (i : Fin 4 × ι) : Scalars :=
  ![score x p,height x,x i,z i,p.1 i,p.2 i]

lemma component_eq (x z : Base ι) (p : Frame ι) (i : Fin 4 × ι) (τ : ℝ) :
    component τ (exactData x z p i) = formula τ x z p i := by
  simp [component,exactData,score,Real.sqrt_sq_eq_abs,abs_of_nonneg (nn _),
    formula,blend,radial,mix,mul_add]

/-- Auxiliary. -/
def resolution (τ ε δ : ℝ) :=
  δ ∈ Set.Ioc (0:ℝ) 1 ∧ ∀ u v : Scalars, (∀ i, |v i| ≤ 36) →
    (∀ i, |u i-v i| < δ) → |component τ u - component τ v| < ε

lemma resolution_exists (τ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ, resolution τ ε δ := by
  let B : Set Scalars := Set.Icc (fun _ => -37) (fun _ => 37)
  have hc : Continuous (component τ) := by unfold component mix back ramp; fun_prop
  have hu := (show IsCompact B from isCompact_Icc).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min 1 δ,⟨lt_min zero_lt_one hδ,min_le_left _ _⟩,?_⟩
  intro u v hv hd
  have hv' : v ∈ B := ⟨fun i => by change -37 ≤ v i; linarith [(abs_le.mp (hv i)).1],
    fun i => by change v i ≤ 37; linarith [(abs_le.mp (hv i)).2]⟩
  have hh (i) := abs_lt.mp ((hd i).trans_le (min_le_left _ _))
  have hu' : u ∈ B := ⟨fun i => by change -37 ≤ u i; linarith [(abs_le.mp (hv i)).1,(hh i).1],
    fun i => by change u i ≤ 37; linarith [(abs_le.mp (hv i)).2,(hh i).2]⟩
  rw [← Real.dist_eq]
  exact hu u hu' v hv' ((dist_pi_lt_iff hδ).mpr fun i => by
    rw [Real.dist_eq]; exact (hd i).trans_le (min_le_right _ _))

/-- Auxiliary. -/
def precision (d a τ ε η : ℝ) :=
  0 < η ∧ ∃ δ, resolution τ ε δ ∧ 4*η < δ ∧ 6*η < (a*d*δ/8)^2

lemma precision_exists (H : Scales d a τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η, precision d a τ ε η := by
  obtain ⟨δ,hδ⟩ := resolution_exists τ hε
  have ha := H.trim
  have hd := H.pos
  have h := hδ.1.1
  let η := min (δ/8) ((a*d*δ/8)^2/12)
  refine ⟨η,by unfold η; positivity,δ,hδ,?_,?_⟩
  · have hh : η ≤ δ/8 := min_le_left _ _
    linarith
  · have hh : η ≤ (a*d*δ/8)^2/12 := min_le_right _ _
    linarith [show 0 < (a*d*δ/8)^2 by positivity]

variable [Nonempty ι] {ε η δ : ℝ}

lemma exact_box (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hx : inCube x) (hp : p ∈ curve g E a) (i : Fin 4 × ι) (j : Fin 6) :
    |exactData x (top g E) p i j| ≤ 36 := by
  have aux {x : Base ι} (h : inCube x) : |x i| ≤ 36 :=
    abs_le.mpr ⟨by linarith [(h i).1],by linarith [(h i).2]⟩
  have hh : -1 ≤ height x := by
    simpa [height,block] using expect_le_expect (s := (univ : Finset ι))
      (f := fun _ => (-1:ℝ)) (g := fun j => x (3,j)) (fun j _ => (hx (3,j)).1)
  fin_cases j
  · change |baseNorm (x-p.1)^2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [nn (x-p.1),diameter hx (curve_cube H hp)]
  · exact abs_le.mpr ⟨by change -36 ≤ height x; linarith,
      by change height x ≤ 36; linarith [cube_height hx]⟩
  · exact aux hx
  · exact aux (top_cube g E)
  · exact aux (curve_cube H hp)
  · exact ((direction h hs hp).2.1 i).trans (by norm_num)

lemma close_components (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hr : 6*η < (a*d*δ/8)^2)
    (hx : inCube x) (hf : FarFromEndpoints g.endpoint (endpoint g E a) τ x)
    (hn : nearest (curve g E a) x p) (hz : baseNorm (x-p.1) ≤ 4*τ)
    (hq : q ∈ curve g E a) (hscore : score x q ≤ score x p + 3*η) (i : Fin 4 × ι) :
    |q.1 i-p.1 i| < δ ∧ |q.2 i-p.2 i| < δ := by
  have hd := H.pos
  have ha := H.trim
  have hδ' := hδ.1
  have hb := strong_excess h hs H hn (perpendicular h H hn hx hz hf) hz q hq
  unfold score at hscore
  have hc : baseNorm (q.1-p.1) < a*d*δ/8 := by
    nlinarith [show 0 < a*d*δ/8 by positivity]
  have lt : 8*a + baseNorm (p.1-q.1) < d/3 := by
    rw [swap]
    have h' := mul_le_mul_of_nonneg_left hδ.2 (mul_pos ha hd).le
    nlinarith [mul_le_mul_of_nonneg_left H.unit ha.le,H.gap]
  have K := (chord h hs ha hn.1 hq lt).2
  constructor
  · apply lt_of_mul_lt_mul_left _ hd.le
    nlinarith only [K.1 i,hc,mul_le_mul_of_nonneg_right H.allowed.le (mul_pos hd hδ').le,
      mul_pos hd hδ']
  · apply lt_of_mul_lt_mul_left _ (mul_pos ha hd).le
    linarith [K.2 i]

/-- The selected frame can be correlated with the requested coordinate.
Paper: `lem:stability`.

[Final Version, Component stability, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
theorem stability (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hη : precision d a τ ε η) (hx : inCube x)
    (hf : FarFromEndpoints g.endpoint (endpoint g E a) τ x)
    (hq : q ∈ curve g E a) (i : Fin 4 × ι)
    (hscore : ∀ p, nearest (curve g E a) x p → baseNorm (x-p.1) ≤ 4*τ →
      score x q ≤ score x p + 3*η)
    {v μ u : ℝ} (hv : |v - score x q| ≤ η) (hμ : |μ-height x| ≤ η) (hu : |u-x i| ≤ η) :
    |component τ ![v,μ,u,top g E i,q.1 i,q.2 i] - field g E a τ x i| < ε := by
  obtain ⟨hη,δ,hδ,h₁,h₂⟩ := hη
  let p := project g E a x
  have hn : nearest (curve g E a) x p := projected g E H x
  have aux (r : Frame ι) (hr : r ∈ curve g E a)
      (hs' : |v - score x r| < δ)
      (h₃ : |q.1 i-r.1 i| < δ) (h₄ : |q.2 i-r.2 i| < δ)
      (he : formula τ x (top g E) r = field g E a τ x) :
      |component τ ![v,μ,u,top g E i,q.1 i,q.2 i] - field g E a τ x i| < ε := by
    rw [← he,← component_eq]
    apply hδ.2 _ _ (exact_box h hs H hx hr i)
    intro j
    fin_cases j <;> simp [exactData] <;> linarith
  by_cases hz : baseNorm (x-p.1) ≤ 4*τ
  · have K := hscore p hn hz
    obtain ⟨h₃,h₄⟩ := close_components h hs H hδ.1 h₂ hx hf hn hz hq K i
    have hl : score x p ≤ score x q := pow_le_pow_left₀ (nn _) (hn.2 _ hq) 2
    exact aux p hn.1 (abs_lt.mpr ⟨by linarith [(abs_le.mp hv).1],by linarith [(abs_le.mp hv).2]⟩)
      h₃ h₄ rfl
  · apply aux q hq (by linarith) (by simp [hδ.1.1]) (by simp [hδ.1.1])
    change _ = formula τ x (top g E) p
    rw [default_formula H.radius (p := q) (by linarith [H.radius,hn.2 _ hq]),
      default_formula H.radius (p := p) (by linarith [H.radius])]

end
end Geo
end PcpForPpad
