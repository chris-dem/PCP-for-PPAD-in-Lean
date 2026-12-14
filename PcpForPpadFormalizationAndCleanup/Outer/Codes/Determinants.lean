import PcpForPpadFormalizationAndCleanup.Outer.Codes.Systematic
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Field

namespace PcpForPpad.Outer
open MvPolynomial Finset
open scoped Matrix NNRat
noncomputable section

variable {K σ R : Type} [Field K] [Fintype σ] [DecidableEq σ] [Fintype R] [DecidableEq R]

/-- Auxiliary. -/
def symbolic (A : (σ → K) →ₗ[K] Matrix R R K) :
    Matrix R R (MvPolynomial (Fin (Fintype.card σ)) K) := Matrix.of fun i j =>
  ∑ s, X (Fintype.equivFin σ s) * C (A (Pi.single s 1) i j)

lemma symbolic_eval (A : (σ → K) →ₗ[K] Matrix R R K) (x : σ → K) :
    eval (x ∘ (Fintype.equivFin σ).symm) (symbolic A).det = (A x).det := by
  rw [RingHom.map_det]
  congr 1
  have he : (∑ s, x s • (Pi.single s 1 : σ → K)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  ext i j
  have h := congrArg (fun M : Matrix R R K => M i j) (congrArg A he)
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at h
  simpa [symbolic] using h

lemma symbolic_degree (A : (σ → K) →ₗ[K] Matrix R R K) :
    (symbolic A).det.totalDegree ≤ Fintype.card R := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_mul _ _).trans
  have hc : totalDegree ((↑(Equiv.Perm.sign π) : ℤ) : MvPolynomial (Fin (Fintype.card σ)) K) = 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial (Fin (Fintype.card σ)) K),totalDegree_C]
  rw [hc,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (b := ∑ _ : R, 1)
  · apply sum_le_sum
    intro i _
    apply totalDegree_finsetSum_le
    intro s _
    exact (totalDegree_mul _ _).trans (by simp)
  · simp

lemma eval_nonzero [Fintype K] [DecidableEq K] {n : ℕ} (p : MvPolynomial (Fin n) K)
    (hp : p ≠ 0) (h : p.totalDegree < Fintype.card K) : ∃ v, eval v p ≠ 0 := by
  by_contra! hz
  have he := schwartz_zippel_totalDegree hp univ
  simp only [Fintype.piFinset_univ,hz,filter_true,card_univ,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow] at he
  rw [div_self (by positivity)] at he
  exact h.not_ge (by exact_mod_cast (one_le_div (by positivity)).mp he)

/-- Each determinant may have its own selector witness. The same final
assignment simultaneously satisfies every rank condition.
Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem simultaneous [Fintype K] [DecidableEq K] {F : Type} [Fintype F]
    {T : F → Type} [∀ f, Fintype (T f)] [∀ f, DecidableEq (T f)]
    (A : ∀ f, (σ → K) →ₗ[K] Matrix (T f) (T f) K)
    (witness : ∀ f, ∃ x, Function.Injective (A f x).mulVec)
    (size : (∑ f, Fintype.card (T f)) < Fintype.card K) :
    ∃ x, ∀ f, Function.Injective (A f x).mulVec := by
  let p := ∏ f, (symbolic (A f)).det
  have hp : p ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro f _
    obtain ⟨x,hx⟩ := witness f
    rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
      ← symbolic_eval] at hx
    exact fun h => hx (by rw [h,map_zero])
  have hd : p.totalDegree < Fintype.card K :=
    lt_of_le_of_lt ((totalDegree_finsetProd _ _).trans
      (sum_le_sum fun f _ => symbolic_degree (A f))) size
  obtain ⟨v,hv⟩ := eval_nonzero p hp hd
  refine ⟨v ∘ Fintype.equivFin σ,fun f => ?_⟩
  rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
    ← symbolic_eval,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  unfold p at hv
  rw [map_prod] at hv
  exact prod_ne_zero_iff.mp hv f (mem_univ _)

/-- Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem degree_budget {r d c q m : ℕ} (hm : m = 2^r) (hr : r^27 ≤ m)
    (hq : 2*26*q ≤ m) (hc : 2*8*c*d.choose c ≤ m^2) (h : 1 < m) :
    26*q*m*r^27 + 8*c*d.choose c < 2^(3*r) := by
  rw [mul_comm 3,pow_mul,← hm]
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right m hq) hr
  have h2 : m^2 < m^3 := Nat.pow_lt_pow_right h (by decide)
  nlinarith

/-- Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem parameter_count (c d : ℕ) :
    Fintype.card (Bool × Bool × Bool × Fin c × Fin d) = 8*c*d := by
  simp; ring

/-- Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem dimension_bounds {m r h q o : ℕ} (hh : h ≤ r^9) (ho : o ≤ h) :
    q*(m*h)*h^2 ≤ q*m*r^27 ∧ q*o*h*h^2 ≤ q*h^4 := by
  constructor
  · have := Nat.mul_le_mul_left (q*m) (Nat.pow_le_pow_left hh 3)
    convert this using 1 <;> ring
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q ho))).trans_eq
      (by ring)

end
end PcpForPpad.Outer
