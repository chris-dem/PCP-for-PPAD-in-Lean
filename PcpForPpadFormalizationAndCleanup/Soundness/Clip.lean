import Mathlib

/-!
# Coordinatewise clipping is nonexpansive

The replica contraction lemma needs a nonexpansive `clip` that maps
replica-constant vectors to replica-constant vectors. Here we check that
coordinatewise clipping to an interval `[lo, hi]` on a Euclidean space has both
properties. Coordinates are indexed by pairs `(i, r)`: base coordinate `i`,
replica `r`.
-/

namespace PcpForPpad

/-- Clip a real number to `[lo, hi]`.

Auxiliary. -/
def clipR (lo hi t : ℝ) : ℝ := max lo (min hi t)

lemma abs_clipR_sub_le (lo hi s t : ℝ) : |clipR lo hi s - clipR lo hi t| ≤ |s - t| := by
  unfold clipR
  rw [max_comm lo, max_comm lo]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have := abs_min_sub_min_le_max hi s hi t
  simpa using this

variable {ι : Type*} [Fintype ι]

/-- Coordinatewise clipping on a Euclidean space.

Paper: `lem:replica-contraction`.

[Lemma 6.1 (Replica contraction), p. 24](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=24) -/
noncomputable def clipE (lo hi : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => clipR lo hi (x i))

/-- Coordinatewise clipping is nonexpansive in the Euclidean norm.

Paper: `lem:replica-contraction`.

[Lemma 6.1 (Replica contraction), p. 24](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=24) -/
theorem clipE_nonexpansive (lo hi : ℝ) (x y : EuclideanSpace ℝ ι) :
    ‖clipE lo hi x - clipE lo hi y‖ ≤ ‖x - y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  simp only [clipE, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have := abs_clipR_sub_le lo hi (x i) (y i)
  have h0 : 0 ≤ |clipR lo hi (x i) - clipR lo hi (y i)| := abs_nonneg _
  rw [← sq_abs (x i - y i)]
  rw [← sq_abs (clipR lo hi (x i) - clipR lo hi (y i))]
  exact pow_le_pow_left₀ h0 this 2

/-- The subspace of vectors constant across replicas.

Paper: `lem:replica-contraction`.

[Lemma 6.1 (Replica contraction), p. 24](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=24) -/
def replicaConst (I R : Type*) [Fintype I] [Fintype R] :
    Submodule ℝ (EuclideanSpace ℝ (I × R)) where
  carrier := {x | ∀ i r r', x (i, r) = x (i, r')}
  add_mem' := by
    intro a b ha hb i r r'
    simp [ha i r r', hb i r r']
  zero_mem' := by intro i r r'; simp
  smul_mem' := by
    intro c a ha i r r'
    simp [ha i r r']

/-- Clipping preserves replica-constant vectors.

Paper: `lem:replica-contraction`.

[Lemma 6.1 (Replica contraction), p. 24](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=24) -/
theorem clipE_mem_replicaConst {I R : Type*} [Fintype I] [Fintype R] (lo hi : ℝ)
    (x : EuclideanSpace ℝ (I × R)) (hx : x ∈ replicaConst I R) :
    clipE lo hi x ∈ replicaConst I R := by
  intro i r r'
  simp [clipE, hx i r r']

end PcpForPpad
