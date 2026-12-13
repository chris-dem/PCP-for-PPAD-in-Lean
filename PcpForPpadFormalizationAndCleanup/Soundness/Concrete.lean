import PcpForPpadFormalizationAndCleanup.Soundness.Clip
import PcpForPpadFormalizationAndCleanup.Soundness.ReplicaContraction

/-!
# Replica contraction in the paper's concrete setting

`replica_contraction` is stated for an abstract subspace and its orthogonal projection.
Here we check that in the concrete replica space (coordinates `(i, r)`, Euclidean norm,
which differs from the paper's `‖·‖_rep` only by the constant factor `1/√(mR)`) the
projection onto replica-constant vectors is the replica mean `X̄`, and restate the lemma
with coordinatewise clipping to `[-1, 2]`, exactly as used in the paper.
-/

namespace PcpForPpad

/-- The replica mean of `x`, repeated over the replicas (the paper's `X̄`).

Paper: `lem:replica-contraction`.

[Lemma 6.1 (Replica contraction), p. 24](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=24) -/
noncomputable def replicaMean {I R : Type*} [Fintype I] [Fintype R]
    (x : EuclideanSpace ℝ (I × R)) : EuclideanSpace ℝ (I × R) :=
  WithLp.toLp 2 (fun p => (∑ r, x (p.1, r)) / Fintype.card R)

/-- The replica mean is the orthogonal projection onto replica-constant vectors, so the
abstract `starProjection` in `replica_contraction` is the paper's `Y ↦ Ȳ`.

Paper: `lem:replica-contraction`.

[Lemma 6.1 (Replica contraction), p. 24](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=24) -/
theorem starProjection_replicaConst {I R : Type*} [Fintype I] [Fintype R] [Nonempty R]
    (x : EuclideanSpace ℝ (I × R)) :
    (replicaConst I R).starProjection x = replicaMean x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro i r r'
    simp [replicaMean]
  · intro w hw
    have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro i _
    have hwi : ∀ r, w (i, r) = w (i, Classical.arbitrary R) := fun r => hw i r _
    simp only [replicaMean, PiLp.sub_apply, star_trivial]
    simp_rw [hwi]
    rw [← Finset.mul_sum]
    apply mul_eq_zero_of_right
    rw [Finset.sum_sub_distrib]
    simp [Finset.card_univ]
    field_simp
    ring

/-- **Replica contraction, concrete form** (Lemma `lem:replica-contraction` with
`cl = clip_{[-1,2]}`): for a linear `A` fixing replica-constant vectors with gap
`‖A Y^⊥‖ ≤ (1-κ)‖Y^⊥‖`, a replica-constant `c`, and `e = ‖X - clip(AX + c)‖`,
`κ ‖X - X̄‖ ≤ e` and `κ ‖X̄ - clip(X̄ + c)‖ ≤ e`.

Paper: `lem:replica-contraction`.

[Lemma 6.1 (Replica contraction), p. 24](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=24) -/
theorem replica_contraction_clip {I R : Type*} [Fintype I] [Fintype R] [Nonempty R]
    (A : EuclideanSpace ℝ (I × R) →ₗ[ℝ] EuclideanSpace ℝ (I × R)) {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hAK : ∀ y ∈ replicaConst I R, A y = y)
    (hgap : ∀ y, ‖A (y - replicaMean y)‖ ≤ (1 - κ) * ‖y - replicaMean y‖)
    (c X : EuclideanSpace ℝ (I × R)) (hc : c ∈ replicaConst I R) :
    κ * ‖X - replicaMean X‖ ≤ ‖X - clipE (-1) 2 (A X + c)‖ ∧
    κ * ‖replicaMean X - clipE (-1) 2 (replicaMean X + c)‖ ≤
      ‖X - clipE (-1) 2 (A X + c)‖ := by
  have hP : ∀ y, (replicaConst I R).starProjection y = replicaMean y :=
    starProjection_replicaConst
  have h := replica_contraction (replicaConst I R) A hκ hκ1 hAK
    (fun y => by rw [hP]; exact hgap y) (clipE (-1) 2) (clipE_nonexpansive (-1) 2)
    (fun y hy => clipE_mem_replicaConst (-1) 2 y hy) c X hc
  simpa only [hP] using h

end PcpForPpad
