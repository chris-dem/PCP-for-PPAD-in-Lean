import Mathlib

/-!
# Finite differences lower the degree

The locally evolving outer representation (Layer 3 of the paper) stores, before
each tape edit, the *increment* `Δ F = F(b + h) - F(b)` of every stored polynomial
array `F`, then the increments of those increments, and so on. This recursion
terminates because each increment has strictly smaller degree in the tape `b`.

For a product of affine factors this is the distributive identity
`∏ (ℓₐ + cₐ) - ∏ ℓₐ = ∑_{∅ ≠ A ⊆ S} (∏_{a ∉ A} ℓₐ) (∏_{a ∈ A} cₐ)`:
an edit shifts each factor by a constant `cₐ`, and every surviving term has lost at
least one variable factor. We verify the identity and the degree drop.
-/

namespace PcpForPpad

open MvPolynomial

/-- **Distributive form of a finite difference.** In any commutative ring, the
increment of a product whose factors are shifted is the sum over nonempty sets `A`
of shifted factors.

Paper: `lem:diff-closure`.

[Lemma 9.1 (Closure under finite differences; degree drop), p. 48](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=48) -/
theorem prod_add_sub_prod {R ι : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι)
    (ℓ c : ι → R) :
    ∏ a ∈ s, (ℓ a + c a) - ∏ a ∈ s, ℓ a =
      ∑ A ∈ s.powerset.erase ∅, (∏ a ∈ s \ A, ℓ a) * ∏ a ∈ A, c a := by
  have h := Finset.prod_add c ℓ s
  simp_rw [add_comm (c _) (ℓ _)] at h
  rw [h, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s)]
  simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Finite differences lower the degree.** Let `F = ∏_{a ∈ S} ℓₐ` be a product of
polynomials of total degree `≤ 1` in the tape variables, and let an additive edit
shift each factor by a constant `cₐ` (so `ℓₐ(b + h) = ℓₐ(b) + cₐ`). Then the
increment `F(b + h) - F(b)` has total degree at most `|S| - 1`.

Paper: `lem:diff-closure`.

[Lemma 9.1 (Closure under finite differences; degree drop), p. 48](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=48) -/
theorem totalDegree_increment_le {σ R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (ℓ : ι → MvPolynomial σ R) (c : ι → R)
    (hℓ : ∀ a ∈ s, (ℓ a).totalDegree ≤ 1) :
    (∏ a ∈ s, (ℓ a + C (c a)) - ∏ a ∈ s, ℓ a).totalDegree ≤ s.card - 1 := by
  rw [prod_add_sub_prod]
  apply totalDegree_finsetSum_le
  intro A hA
  rw [Finset.mem_erase, Finset.mem_powerset] at hA
  obtain ⟨hne, hsub⟩ := hA
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (∏ a ∈ s \ A, ℓ a).totalDegree ≤ (s \ A).card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ a ∈ s \ A, (ℓ a).totalDegree ≤ ∑ _a ∈ s \ A, 1 :=
          Finset.sum_le_sum fun a ha => hℓ a (Finset.mem_sdiff.1 ha).1
      _ = (s \ A).card := by simp
  have h2 : (∏ a ∈ A, (C (c a) : MvPolynomial σ R)).totalDegree = 0 := by
    rw [← map_prod]; exact totalDegree_C _
  have h3 : (s \ A).card ≤ s.card - 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    have : 0 < A.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
    omega
  omega

end PcpForPpad
