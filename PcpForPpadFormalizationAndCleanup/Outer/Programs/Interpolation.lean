import PcpForPpadFormalizationAndCleanup.Outer.Programs.Shift

namespace PcpForPpad.Outer.Program
noncomputable section
open Finset Polynomial
open scoped Fin.NatCast
variable {n ℓ : ℕ} {K : Type} [Field K] {ζ ω : K}

/-- Auxiliary. -/
def lagrange (ℓ : ℕ) (ω : K) (j : ℕ) : K[X] :=
  C ((2:K)^ℓ)⁻¹ * ∑ a ∈ range (2^ℓ), C (((ω^j)⁻¹)^a) * X^a

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem lagrange_value (h : IsPrimitiveRoot ω (2^ℓ)) (h2 : (2:K) ≠ 0)
    {i j : ℕ} (hi : i < 2^ℓ) (hj : j < 2^ℓ) :
    (lagrange ℓ ω j).eval (ω^i) = if i = j then 1 else 0 := by
  simp only [lagrange,eval_mul,eval_C,eval_finsetSum,eval_pow,eval_X,← mul_pow]
  rw [geometric (by positivity) h hj hi]
  by_cases he : i = j
  · simp [he,h2]
  simp [he,Ne.symm he]

/-- Auxiliary. -/
def interpolate (ℓ : ℕ) (ω : K) (f : ArrayK ℓ K) :=
  ∑ x, C (f x) * lagrange ℓ ω (val x)

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem interpolate_value (h : IsPrimitiveRoot ω (2^ℓ)) (h2 : (2:K) ≠ 0)
    (f : ArrayK ℓ K) (x : Address ℓ) :
    (interpolate ℓ ω f).eval (ω^val x) = f x := by
  have he (y : Address ℓ) : val x = val y ↔ x = y := by
    rw [val,val,← Fin.ext_iff,Equiv.apply_eq_iff_eq]
  simp only [interpolate,eval_finsetSum,eval_mul,eval_C,
    fun y => lagrange_value h h2 (i := val x) (j := val y) (digit x).isLt (digit y).isLt,he]
  simp

lemma offset_comp (x : Address n) (a b : ℕ) :
    (offset n b).symm ((offset n a).symm x) = (offset n (a+b)).symm x := by
  simp only [offset,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.apply_symm_apply,
    Equiv.addRight_symm_apply,Nat.cast_add]
  congr 1
  abel

namespace Op

/-- At each doubling, retain the previous sum and add one weighted
translate of it. This shares the entire smaller window.
Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
def window (n : ℕ) (ζ w : K) : ℕ → Op n K
  | 0 => keep
  | b+1 => seq (window n ζ w b) (add keep (seq (shiftBy n ζ (2^b)) (scale (w^(2^b)))))

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem window_run (h : IsPrimitiveRoot ζ (2^n)) (h2 : (2:K) ≠ 0)
    (w : K) (ℓ : ℕ) (f : ArrayK n K) (x : Address n) :
    (window n ζ w ℓ).run f x = ∑ a ∈ range (2^ℓ), w^a * cyclic a f x := by
  induction ℓ generalizing x with
  | zero => simp [window,run,cyclic,offset]
  | succ b ih =>
    rw [window,run,run,run,run,run,shift_run h h2,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      pow_succ,Nat.mul_two,sum_range_add]
    simp only [cyclic,Function.comp_apply,ih,mul_sum,offset_comp,pow_add,mul_assoc]

/-- Auxiliary. -/
def timesLagrange (n ℓ : ℕ) (ζ ω : K) (j : ℕ) :=
  seq (window n ζ (ω^j)⁻¹ ℓ) (scale ((2:K)^ℓ)⁻¹)

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem multiply_run (h : IsPrimitiveRoot ζ (2^n)) (h2 : (2:K) ≠ 0)
    (ℓ : ℕ) (ω : K) (j : ℕ) (f : ArrayK n K) (x : Address n) :
    (timesLagrange n ℓ ζ ω j).run f x =
      ((2:K)^ℓ)⁻¹ * ∑ a ∈ range (2^ℓ), ((ω^j)⁻¹)^a * cyclic a f x := by
  rw [timesLagrange,run,run,Pi.smul_apply,smul_eq_mul,window_run h h2]

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem multiply_size (n ℓ : ℕ) (ζ ω : K) (j : ℕ) :
    (timesLagrange n ℓ ζ ω j).size ≤ ℓ*(2*n^2+45*n+3)+1 := by
  apply Nat.add_le_add_right
  induction ℓ with
  | zero => simp [window,size]
  | succ b ih =>
    rw [window,size,size,size,size,size,Nat.succ_mul]
    linarith [shift_size n ζ (2^b)]

end Op
end
end PcpForPpad.Outer.Program
