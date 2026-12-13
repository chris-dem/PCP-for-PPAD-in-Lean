module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A label is sampled uniformly, even when other labels act identically. -/
@[expose] public section
namespace PcpForPpad
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

/-- Paper: `lem:walk`.

[Final Version, Labelled averages, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
abbrev Walk (V D : Type) := D → Equiv.Perm V

namespace Walk
variable {V D U : Type} [Fintype V] [Fintype D] [Fintype U]

/-- Auxiliary. Euclidean coordinates, with the same norm as the soundness proofs. -/
abbrev vec (f : V → ℝ) : EuclideanSpace ℝ V := WithLp.toLp 2 f

lemma norm_sq (f : V → ℝ) : ‖vec f‖ ^ 2 = ∑ x, f x ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, vec, Real.norm_eq_abs]

lemma dot (f g : V → ℝ) : ⟪vec f, vec g⟫ = ∑ x, f x * g x := by
  simp [PiLp.inner_apply, vec, mul_comm]

lemma expect_pair (f : V × U → ℝ) :
    𝔼 p, f p = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← univ_product_univ, expect_product]

lemma square_mean_le [Nonempty V] (f : V → ℝ) : (𝔼 x, f x)^2 ≤ 𝔼 x, f x^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)

lemma norm_reindex (e : U ≃ V) (f : V → ℝ) : ‖vec (f ∘ e)‖ = ‖vec f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, norm_sq]
  exact e.sum_comp (fun x => f x ^ 2)

variable (P : Walk V D)

/-- Auxiliary. -/
def avg (f : V → ℝ) (x : V) := 𝔼 d, f (P d x)

/-- Paper: `lem:walk`.

[Final Version, Labelled averages, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
def op : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun f := vec (P.avg f)
  map_add' _ _ := by ext; simp [avg, vec, expect_add_distrib]
  map_smul' _ _ := by ext; simp [avg, vec, mul_expect]

/-- Auxiliary. -/
def back : Walk V D := fun d => (P d).symm

/-- Auxiliary. -/
def transport (e : U ≃ V) : Walk U D := fun d => e.trans ((P d).trans e.symm)

/-- Auxiliary. -/
def rows (I : Type) : Walk (I × V) D := fun d => Equiv.prodCongr (Equiv.refl I) (P d)

/-- Paper: `lem:walk`.

[Final Version, Labelled averages, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem dual (f g : V → ℝ) :
    ⟪P.op (vec f), vec g⟫ = ⟪vec f, P.back.op (vec g)⟫ := by
  change ⟪vec (P.avg f), vec g⟫ = ⟪vec f, vec (P.back.avg g)⟫
  simp only [dot, avg, expect_mul, mul_expect, ← expect_sum_comm]
  apply expect_congr rfl
  intro d _
  exact Fintype.sum_equiv (P d) _ _ (by intro x; simp [back])

/-- An inverse pairing concerns labels, so parallel edges survive.
Paper: `lem:walk`.

[Final Version, Labelled averages, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem symmetric (r : Equiv.Perm D) (hr : ∀ d, P (r d) = (P d).symm) :
    P.op.IsSymmetric := by
  have he : P.back.op = P.op := by
    ext f x
    exact Fintype.expect_equiv r _ _ (by intro d; simp [back, hr])
  intro f g
  exact (P.dual f g).trans (by rw [he])

section
variable [Nonempty D]

/-- Paper: `lem:walk`.

[Final Version, Labelled averages, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem stationary (f : V → ℝ) : 𝔼 x, P.avg f x = 𝔼 x, f x := by
  unfold avg
  rw [expect_comm]
  exact (expect_congr rfl fun d _ => Fintype.expect_equiv (P d) _ f (fun _ => rfl)).trans
    (Fintype.expect_const _)

omit [Fintype V] in
lemma interval {a b : ℝ} {f : V → ℝ} (h : ∀ x, f x ∈ Set.Icc a b) (x : V) :
    P.avg f x ∈ Set.Icc a b :=
  ⟨le_expect univ_nonempty (fun d _ => (h (P d x)).1),
    expect_le univ_nonempty (fun d _ => (h (P d x)).2)⟩

omit [Fintype V] in
lemma constant (c : ℝ) : P.avg (fun _ => c) = fun _ => c := by
  ext; exact Fintype.expect_const _

/-- Paper: `lem:walk`.

[Final Version, Labelled averages, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem nonexpansive (f : V → ℝ) : ‖vec (P.avg f)‖ ≤ ‖vec f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq, norm_sq]
  calc
    _ ≤ ∑ x, 𝔼 d, f (P d x) ^ 2 := sum_le_sum fun x _ => square_mean_le _
    _ = _ := by
      rw [← expect_sum_comm]
      exact (expect_congr rfl fun d _ => Equiv.sum_comp (P d) (fun x => f x ^ 2)).trans
        (Fintype.expect_const _)

end

/-- Paper: `lem:walk`.

[Final Version, Labelled averages, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
def Contracts (l : ℝ) : Prop :=
  ∀ f : V → ℝ, (𝔼 x, f x) = 0 → ‖vec (P.avg f)‖ ≤ l * ‖vec f‖

variable {P} {l : ℝ}

lemma Contracts.mono (h : P.Contracts l) {r : ℝ} (hl : l ≤ r) : P.Contracts r :=
  fun f hf => (h f hf).trans (by gcongr)

/-- Paper: `lem:walk`.

[Final Version, Labelled averages, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem Contracts.transport (h : P.Contracts l) (e : U ≃ V) :
    (P.transport e).Contracts l := by
  intro f hf
  rw [← norm_reindex e.symm f, ← norm_reindex e.symm ((P.transport e).avg f)]
  have he : ((P.transport e).avg f) ∘ e.symm = P.avg (f ∘ e.symm) := by
    ext; simp [avg, Walk.transport]
  rw [he]
  exact h _ ((Fintype.expect_equiv e.symm _ f (fun _ => rfl)).trans hf)

/-- Apply a single contraction bound independently to each row.
Paper: `lem:walk`.

[Final Version, Labelled averages, p. 16](../../paper/PCP-for-PPAD-final.pdf#page=16) -/
theorem Contracts.rows (h : P.Contracts l) (hl : 0 ≤ l) (f : U × V → ℝ)
    (hf : ∀ i, (𝔼 j, f (i,j)) = 0) :
    ‖vec ((P.rows U).avg f)‖ ≤ l * ‖vec f‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, norm_sq, norm_sq, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hi := pow_le_pow_left₀ (norm_nonneg _) (h (fun j => f (i,j)) (hf i)) 2
  rw [mul_pow, norm_sq, norm_sq] at hi
  exact hi

end Walk
end
end PcpForPpad
