import PcpForPpadFormalizationAndCleanup.Outer.Programs.Fourier

namespace PcpForPpad.Outer.Program
open Finset
variable {n : ℕ} {K : Type} [Field K] {ζ : K}

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem geometric {m : ℕ} (hm : 0 < m) (h : IsPrimitiveRoot ζ m) {i j : ℕ}
    (hi : i < m) (hj : j < m) :
    ∑ y ∈ range m, ((ζ^i)⁻¹ * ζ^j)^y = if i = j then (m:K) else 0 := by
  have hn := h.ne_zero hm.ne'
  split
  · subst j; simp [hn]
  · rename_i hne
    have hu : (ζ^i)⁻¹ * ζ^j ≠ 1 := by
      intro he
      have hh := congrArg (ζ^i * ·) he
      rw [mul_inv_cancel_left₀ (pow_ne_zero _ hn),mul_one] at hh
      exact hne (h.pow_inj hi hj hh.symm)
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hu)
    rw [geom_sum_mul,mul_pow,inv_pow,← pow_mul,← pow_mul,mul_comm i,mul_comm j,
      pow_mul,pow_mul,h.pow_eq_one]
    simp

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem root_orthogonal (h : IsPrimitiveRoot ζ (2^n)) (x z : Address n) :
    ∑ y : Address n, ζ⁻¹^(val x*val y) * ζ^(val y*val z) =
      if x = z then (2:K)^n else 0 := by
  have hh := geometric (by positivity) h (digit x).isLt (digit z).isLt
  rw [← Fin.sum_univ_eq_sum_range] at hh
  rw [← Equiv.sum_comp digit] at hh
  have he : (digit x).val = (digit z).val ↔ x = z := by
    rw [← Fin.ext_iff,Equiv.apply_eq_iff_eq]
  simp only [he,Nat.cast_pow,Nat.cast_ofNat] at hh
  refine Eq.trans (sum_congr rfl fun y _ => ?_) hh
  simp only [val,mul_pow,inv_pow,← pow_mul,mul_comm]

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem inverse_sum (h : IsPrimitiveRoot ζ (2^n)) (f : ArrayK n K) :
    dft ζ⁻¹ (dft ζ f) = (2:K)^n • f := by
  funext x
  simp only [dft,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,root_orthogonal h]
  simp

namespace Op

/-- Auxiliary. -/
def inverse (n : ℕ) (ζ : K) : Op n K := seq (fft n ζ⁻¹) (scale ((2:K)^n)⁻¹)

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem inverse_run (h : IsPrimitiveRoot ζ (2^n)) (h2 : (2:K) ≠ 0) (f : ArrayK n K) :
    (inverse n ζ).run (dft ζ f) = f := by
  have he : ζ⁻¹^(2^n) = 1 := by rw [inv_pow,h.pow_eq_one,inv_one]
  rw [inverse,run,run,fft_run _ _ he,inverse_sum h,inv_smul_smul₀ (pow_ne_zero _ h2)]

/-- Auxiliary. -/
def diagonal (ζ : K) : Op n K :=
  allBits fun i b => ζ^(b.val * 2^i.val)

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem diagonal_run (ζ : K) (f : ArrayK n K) (x : Address n) :
    (diagonal ζ).run f x = ζ^val x * f x := by
  rw [diagonal,allBits_run,val_sum,prod_pow_eq_pow_sum]

end Op
end PcpForPpad.Outer.Program
