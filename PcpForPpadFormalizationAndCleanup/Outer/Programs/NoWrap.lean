import PcpForPpadFormalizationAndCleanup.Outer.Programs.Interpolation

namespace PcpForPpad.Outer.Program
open Polynomial Finset
variable {K : Type} [Field K] {n ℓ : ℕ} {ζ : K}

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem no_wrap (p : K[X]) (a : ℕ) (h : p.natDegree + a < 2^n) (x : Address n) :
    cyclic a (fun i => p.coeff (val i)) x = (p * X^a).coeff (val x) := by
  obtain ⟨y,rfl⟩ := (offset n a).surjective x
  simp only [cyclic,Function.comp_apply,Equiv.symm_apply_apply,offset_val]
  by_cases he : val y+a < 2^n
  · rw [Nat.mod_eq_of_lt he,coeff_mul_X_pow]
  · have hy : val y < 2^n := (digit y).isLt
    have hm : (val y+a) % (2^n) < a := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < val y),
      coeff_mul_X_pow',ite_eq_right hm.not_ge]

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem lagrange_coeff (h : IsPrimitiveRoot ζ (2^n)) (h2 : (2:K) ≠ 0) (p : K[X])
    (hd : p.natDegree + (2^ℓ-1) < 2^n) (ω : K) (j : ℕ) (x : Address n) :
    (Op.timesLagrange n ℓ ζ ω j).run (fun i => p.coeff (val i)) x =
      (lagrange ℓ ω j * p).coeff (val x) := by
  rw [Op.multiply_run h h2,lagrange,mul_assoc,coeff_C_mul,sum_mul,finsetSum_coeff]
  congr 1
  apply sum_congr rfl
  intro a ha
  have := mem_range.mp ha
  rw [mul_assoc,coeff_C_mul,mul_comm (X ^ a),no_wrap p a (by omega)]

end PcpForPpad.Outer.Program
