import PcpForPpadFormalizationAndCleanup.Geometry.Procedures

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

variable {m L n b : ℕ} {R : Type} [Fintype R] [Nonempty R]
  {ε η C ξ : ℝ} [Nonempty ι]

/-- Auxiliary. One fixed transcript per replica and coordinate. -/
def vector (T : (Fin 4 × ι) × R → Trial ι m L) (a τ : ℝ) (n b : ℕ) :
    Rep (Fin 4 × ι) R :=
  WithLp.toLp 2 fun j => (T j).table.estimate a τ n b j.1.1

/-- Paper: `lem:geo-interface`.

[Final Version, Assembly adapters, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem vector_error (h : Regular g) (hs : Separated g E d)
    (H : Scales d a τ) (hx : inCube x) (hf : FarFromEndpoints g.endpoint (endpoint g E a) τ x)
    (D : Dictionary g E τ) (hξ : ξ ∈ Set.Icc (2/5:ℝ) (3/5))
    (hL : 0 < L) (hp : tuned d a τ ε η n b) (hε : 0 < ε)
    (T : (Fin 4 × ι) × R → Trial ι m L) (hi : ∀ j, (T j).index = j.1)
    (A : Access D x ξ a η ε C n (Law.uniform _) T) :
    repNorm (vector T a τ n b - repeatVector R (field g E a τ x)) ≤ ε := by
  let _ : NeZero m := ⟨A.mean.1.ne'⟩
  have K := average_accuracy h hs H hx hf D hξ hL hp (Law.uniform _) T A.charges
  rw [Law.uniform_moment,Fintype.expect_eq_sum_div_card] at K
  simp only [Trial.error,hi,sq_abs] at K
  apply le_of_sq_le_sq _ hε.le
  rw [repNorm,mul_pow,Real.sq_sqrt (by positivity)]
  simpa [vector,repeatVector,show (2:ℝ)^2 = 4 by norm_num] using K

variable {N : ℕ} {I : EOLCircuitInstance N}

/-- Paper: `lem:geo-interface`.

[Final Version, Assembly adapters, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem geometry_spec (u : UniformBounds) (D : InstanceData I) (A : AnalysisData D)
    (h : Regular D.outer) (hs : Separated D.outer D.binary d) (H : Scales d a u.τ)
    (hp : A.point = endpoint D.outer D.binary a) (hv : A.field = field D.outer D.binary a u.τ)
    (hc : u.budget.c ≤ u.τ/2) (hb : (u.b.β : ℝ) ∈ Set.Ioc (0:ℝ) u.τ) : GeometrySpec u D A := by
  constructor
  · rw [hp]
    exact (geometry h hs H).1
  · rw [hp,hv]
    intro x hx hf
    exact (mul_le_mul_of_nonneg_right hc hb.1.le).trans (((geometry h hs H).2.2 x hx hf).2 _ hb)

/-- A caller supplies the finite tape list on its own replica layout.
Paper: `lem:geo-interface`.

[Final Version, Assembly adapters, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem access_spec (u : UniformBounds) (D : InstanceData I) (A : AnalysisData D)
    (h : Regular D.outer) (hs : Separated D.outer D.binary d) (H : Scales d a u.τ)
    (hp : A.point = endpoint D.outer D.binary a) (hv : A.field = field D.outer D.binary a u.τ)
    (B : Dictionary D.outer D.binary u.τ) (hL : 0 < L)
    (ht : tuned d a u.τ ε η n b) (he : 0 < ε) (he' : ε < u.budget.c*u.budget.κ/100)
    (supply : ∀ x, inCube x → FarFromEndpoints D.outer.endpoint A.point u.τ (baseMean x) →
      ∃ (T : (Fin 4 × D.l.Bit) × D.l.Copy → Trial D.l.Bit m L) (ξ C : ℝ),
        ξ ∈ Set.Icc (2/5:ℝ) (3/5) ∧ (∀ j, (T j).index = j.1) ∧
        A.estimate x = vector T a u.τ n b ∧ Access B (baseMean x) ξ a η ε C n (Law.uniform _) T) :
    AccessSpec u D A := by
  constructor
  intro x hx hf
  obtain ⟨T,ξ,C,hξ,hi,heq,ha⟩ := supply x hx hf
  rw [hp] at hf
  rw [heq,hv]
  exact (vector_error h hs H (baseMean_inCube hx) hf B hξ hL ht he T hi ha).trans_lt he'

/-- Specialize the existing replica argument with the constructed field.
Paper: `lem:geo-interface`.

[Final Version, Assembly adapters, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem decode (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    {A : Rep (Fin 4 × ι) R →ₗ[ℝ] Rep (Fin 4 × ι) R} {κ β : ℝ}
    (hk : κ ∈ Set.Ioc (0:ℝ) 1) (hm : Mixing A κ) (hb : β ∈ Set.Ioc (0:ℝ) τ)
    (X : Rep (Fin 4 × ι) R) (hx : inCube X)
    (hr : FarFromEndpoints g.endpoint (endpoint g E a) τ (baseMean X) →
      repNorm (X - clipE (-1) 2 (A X + β • repeatVector R (field g E a τ (baseMean X)))) <
        β * (τ/2) * κ) :
    ∃ w, g.endpoint w ∧ relDist (rounded (baseMean X)) (E w) ≤ 4 * (10*τ)^2 :=
  decoding_core_in_cube hk.1 hk.2 hm g.endpoint (endpoint g E a) E (geometry h hs H).1
    (field g E a τ) (β := β) (c := τ/2) (fun y hy hf => ((geometry h hs H).2.2 y hy hf).2 β hb)
    X hx hr

end
end Geo
end PcpForPpad
