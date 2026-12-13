import Mathlib

/-!
# The replica contraction lemma

This file verifies the abstract core of the soundness argument of the paper
(Section "Assembly", Lemmas *Replica contraction*, *Coarse synchronization*
and Theorem *Endpoint proximity*).

Setting. `E` is a real inner product space (in the paper: the space of all replica
values `X = (X_{ir})` with the replica norm `‖·‖_rep`). `K` is the closed subspace of
vectors that are constant across replicas, and `J = K.starProjection` is the
orthogonal projection onto it (in the paper `J X = X̄`, the vector of replica means).

* `A` is the replica averaging operator. It fixes `K` and contracts the
  orthogonal complement by a factor `1 - κ` (the expander gap).
* `clip` is any nonexpansive map sending `K` to `K` (in the paper: coordinatewise
  clipping to `[-1,2]`, see `clip_nonexpansive` below).
-/

namespace PcpForPpad

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal projection is the closest point of `K`. -/
lemma norm_sub_starProjection_le (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (y g : E) (hg : g ∈ K) : ‖y - K.starProjection y‖ ≤ ‖y - g‖ := by
  rw [starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (⟨g, hg⟩ : K)

/-- `y - J y` is no longer than `y`. -/
lemma norm_sub_starProjection_le_norm (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (y : E) : ‖y - K.starProjection y‖ ≤ ‖y‖ := by
  simpa using norm_sub_starProjection_le K y 0 K.zero_mem

/-- **Replica contraction lemma** (Lemma "Clipping and replica means" of the paper,
which also yields coarse synchronization).

Let `F = clip (A X + c)` with `c` constant across replicas and let `e = ‖X - F‖`.
Then `X` is within `e / κ` of its mean, and the mean is an `e / κ`-approximate
fixed point of the clipped step `Y ↦ clip (Y + c)`.
The argument never exchanges averaging and clipping.

Paper: `lem:replica-contraction`.

[Lemma 6.1 (Replica contraction), p. 24](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=24) -/
theorem replica_contraction (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (A : E →ₗ[ℝ] E) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hAK : ∀ y ∈ K, A y = y)
    (hgap : ∀ y, ‖A (y - K.starProjection y)‖ ≤ (1 - κ) * ‖y - K.starProjection y‖)
    (clip : E → E) (hclip : ∀ x y, ‖clip x - clip y‖ ≤ ‖x - y‖)
    (hclipK : ∀ y ∈ K, clip y ∈ K)
    (c X : E) (hc : c ∈ K) :
    κ * ‖X - K.starProjection X‖ ≤ ‖X - clip (A X + c)‖ ∧
    κ * ‖K.starProjection X - clip (K.starProjection X + c)‖ ≤ ‖X - clip (A X + c)‖ := by
  set J := K.starProjection with hJ
  set F := clip (A X + c) with hF
  set g := clip (J X + c) with hg
  set e := ‖X - F‖ with he
  have hJX : J X ∈ K := K.starProjection_apply_mem X
  have hgK : g ∈ K := hclipK _ (K.add_mem hJX hc)
  have hJg : J g = g := (K.starProjection_eq_self_iff).2 hgK
  -- `‖F - g‖ ≤ (1 - κ) ‖X - J X‖`
  have hFg : ‖F - g‖ ≤ (1 - κ) * ‖X - J X‖ := by
    calc ‖F - g‖ ≤ ‖(A X + c) - (J X + c)‖ := hclip _ _
      _ = ‖A (X - J X)‖ := by rw [map_sub, hAK _ hJX]; congr 1; abel
      _ ≤ (1 - κ) * ‖X - J X‖ := hgap X
  -- `‖F - J F‖ ≤ ‖F - g‖`
  have hQF : ‖F - J F‖ ≤ ‖F - g‖ := norm_sub_starProjection_le K F g hgK
  -- decomposition of `X - J X`
  have hdec : X - J X = ((X - F) - J (X - F)) + (F - J F) := by
    rw [map_sub]; abel
  have hQ : ‖X - J X‖ ≤ e + (1 - κ) * ‖X - J X‖ := by
    calc ‖X - J X‖ = ‖((X - F) - J (X - F)) + (F - J F)‖ := by rw [← hdec]
      _ ≤ ‖(X - F) - J (X - F)‖ + ‖F - J F‖ := norm_add_le _ _
      _ ≤ e + (1 - κ) * ‖X - J X‖ := by
        gcongr
        · exact norm_sub_starProjection_le_norm K _
        · exact hQF.trans hFg
  have h1 : κ * ‖X - J X‖ ≤ e := by linarith
  refine ⟨h1, ?_⟩
  -- the mean
  have hdec2 : J X - g = J (X - F) + J (F - g) := by
    rw [map_sub, map_sub, hJg]; abel
  have hmean : ‖J X - g‖ ≤ e + (1 - κ) * ‖X - J X‖ := by
    calc ‖J X - g‖ = ‖J (X - F) + J (F - g)‖ := by rw [hdec2]
      _ ≤ ‖J (X - F)‖ + ‖J (F - g)‖ := norm_add_le _ _
      _ ≤ e + (1 - κ) * ‖X - J X‖ := by
        gcongr
        · exact K.norm_starProjection_apply_le _
        · exact (K.norm_starProjection_apply_le _).trans hFg
  have hκ' : 0 ≤ 1 - κ := by linarith
  have he0 : 0 ≤ e := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 hκ']

/-- **Coarse synchronization, abstract form.** With no clipping and no drift,
`κ ‖X - X̄‖ ≤ ‖X - A X‖`. In the paper the right-hand side is bounded using only
the coarse direct-cone bound, so no decision needs to be correct.

Paper: `lem:replica-contraction`, `lem:coarse-sync`.

[Lemma 6.1 (Replica contraction), p. 24](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=24)
[Lemma 6.5 (Coarse synchronization), p. 27](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=27) -/
theorem coarse_sync (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (A : E →ₗ[ℝ] E) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hAK : ∀ y ∈ K, A y = y)
    (hgap : ∀ y, ‖A (y - K.starProjection y)‖ ≤ (1 - κ) * ‖y - K.starProjection y‖)
    (X : E) : κ * ‖X - K.starProjection X‖ ≤ ‖X - A X‖ := by
  have := (replica_contraction K A hκ hκ1 hAK hgap id (fun x y => le_rfl)
    (fun y hy => hy) 0 X K.zero_mem).1
  simpa using this

/-- **Endpoint proximity, abstract form.** Suppose the field `v` maps repeated vectors
to repeated vectors and has the displacement property: at every point `Y` that is
`far` from the desired endpoints, the clipped step moves `Y` by at least `c_* β`.
If, whenever the mean `X̄` is far, the fine residual
`‖X - clip (A X + β v(X̄))‖` is below `β c_* κ`, then the mean is not far.

Paper: `thm:proximity`.

[Theorem 6.7 (Endpoint proximity), p. 28](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=28) -/
theorem endpoint_proximity (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (A : E →ₗ[ℝ] E) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hAK : ∀ y ∈ K, A y = y)
    (hgap : ∀ y, ‖A (y - K.starProjection y)‖ ≤ (1 - κ) * ‖y - K.starProjection y‖)
    (clip : E → E) (hclip : ∀ x y, ‖clip x - clip y‖ ≤ ‖x - y‖)
    (hclipK : ∀ y ∈ K, clip y ∈ K)
    (v : E → E) (hvK : ∀ y ∈ K, v y ∈ K) (far : E → Prop) {β cstar : ℝ}
    (hdisp : ∀ Y, far Y → cstar * β ≤ ‖clip (Y + β • v Y) - Y‖)
    (X : E)
    (hres : far (K.starProjection X) →
      ‖X - clip (A X + β • v (K.starProjection X))‖ < β * cstar * κ) :
    ¬ far (K.starProjection X) := by
  intro hfar
  have hc : β • v (K.starProjection X) ∈ K :=
    K.smul_mem β (hvK _ (K.starProjection_apply_mem X))
  have h2 := (replica_contraction K A hκ hκ1 hAK hgap clip hclip hclipK _ X hc).2
  have h3 := hdisp _ hfar
  have h4 := hres hfar
  rw [norm_sub_rev] at h3
  nlinarith

end PcpForPpad
