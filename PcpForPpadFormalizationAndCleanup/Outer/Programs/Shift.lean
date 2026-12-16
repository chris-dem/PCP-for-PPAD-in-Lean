import PcpForPpadFormalizationAndCleanup.Outer.Programs.Inverse

namespace PcpForPpad.Outer.Program
open Finset
open scoped Fin.NatCast
variable {n : ℕ} {K : Type} [Field K] {ζ : K}

/-- Auxiliary. -/
def offset (n a : ℕ) : Equiv.Perm (Address n) :=
  digit.trans ((Equiv.addRight (a : Fin (2^n))).trans digit.symm)

/-- Auxiliary. -/
def cyclic (a : ℕ) (f : ArrayK n K) : ArrayK n K := f ∘ (offset n a).symm

lemma offset_val (x : Address n) (a : ℕ) : val (offset n a x) = (val x+a) % (2^n) := by
  simp [val,offset,Fin.val_add,Fin.val_natCast]

lemma pow_mod {m : ℕ} (h : ζ^m = 1) (a : ℕ) : ζ^(a%m) = ζ^a := by
  conv_rhs => rw [← Nat.mod_add_div a m,pow_add,pow_mul,h,one_pow,mul_one]

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem dft_shift (h : ζ^(2^n) = 1) (a : ℕ) (f : ArrayK n K) (x : Address n) :
    dft ζ (cyclic a f) x = (ζ^a)^val x * dft ζ f x := by
  rw [dft,← Equiv.sum_comp (offset n a),dft,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [cyclic,Function.comp_apply,Equiv.symm_apply_apply,offset_val]
  rw [mul_comm (val x),pow_mul,pow_mod h,pow_add,mul_pow,
    mul_comm (val x),pow_mul,mul_comm _ ((ζ^a)^val x),mul_assoc]

namespace Op

/-- Implement shifts through diagonalization so their topology is
independent of the address and of any carries.
Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
def shiftBy (n : ℕ) (ζ : K) (a : ℕ) := seq (fft n ζ) (seq (diagonal (ζ^a)) (inverse n ζ))

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem shift_run (h : IsPrimitiveRoot ζ (2^n)) (h2 : (2:K) ≠ 0) (a : ℕ) (f : ArrayK n K) :
    (shiftBy n ζ a).run f = cyclic a f := by
  have he : (diagonal (ζ^a)).run (dft ζ f) = dft ζ (cyclic a f) :=
    funext fun x => (diagonal_run ..).trans (dft_shift h.pow_eq_one _ _ _).symm
  rw [shiftBy,run,run,fft_run _ _ h.pow_eq_one,he,inverse_run h h2]

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem shift_size (n : ℕ) (ζ : K) (a : ℕ) : (shiftBy n ζ a).size ≤ 2*n^2+45*n+1 := by
  simp only [shiftBy,size,diagonal,allBits,size_diag,List.length_finRange,inverse]
  linarith [fft_size n ζ, fft_size n ζ⁻¹]

end Op
end PcpForPpad.Outer.Program
