import PcpForPpadFormalizationAndCleanup.Outer.Programs.Radix

namespace PcpForPpad.Outer.Program
open Finset
variable {n : ℕ} {K : Type} [Field K]

/-- Auxiliary. -/
def asZ (b : Fin 2) : ZMod 2 := b

/-- Auxiliary. -/
def binary (x : Address n) : Bits (Fin n) := fun i => asZ (x i)

/-- Auxiliary. -/
def hadamard (f : ArrayK n K) (x : Address n) :=
  ∑ y, walsh K (binary x) (binary y) * f y

namespace Op

/-- Auxiliary. -/
def sumDiff : Op (n+1) K :=
  add (copyBit 0) (seq (copyBit 1) (weight 0 fun b => (-1)^b.val))

/-- Auxiliary. -/
def had : (m : ℕ) → Op m K
  | 0 => keep
  | m+1 => seq ((had m).rename Fin.succ) sumDiff

lemma sign_join (K : Type) [Field K] (b c : Fin 2) (x y : Address n) :
    walsh K (binary (joinBit b x)) (binary (joinBit c y)) =
      (-1)^(b.val*c.val) * walsh K (binary x) (binary y) := by
  have he : dotBit (binary (joinBit b x)) (binary (joinBit c y)) =
      asZ b * asZ c + dotBit (binary x) (binary y) := by
    simp [dotBit,binary,Fin.sum_univ_succ]
  unfold walsh
  rw [he,ZMod.val_add,← neg_one_pow_eq_pow_mod_two,pow_add]
  have hv : (asZ b * asZ c).val = b.val*c.val := by
    fin_cases b <;> fin_cases c <;> rfl
  rw [hv]

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem had_run (n : ℕ) (f : ArrayK n K) : (had n).run f = hadamard f := by
  induction n with
  | zero =>
    funext x
    rw [hadamard,Fintype.sum_unique]
    simp [had,run,walsh,dotBit]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    funext x
    obtain ⟨⟨b,u⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).surjective x
    change (had (n+1)).run f (joinBit b u) = hadamard f (joinBit b u)
    simp only [had,run,sumDiff,Pi.add_apply,copyBit_run,raise_run,ih]
    conv_rhs => rw [hadamard,sum_bits]
    simp [hadamard,sign_join,mul_sum,mul_assoc]

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem had_size (n : ℕ) : (had (K := K) n).size = 10*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [had,size,size_rename,ih,sumDiff,copyBit,mask]
    omega

end Op

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem had_twice (f : ArrayK n K) : hadamard (hadamard f) = (2:K)^n • f := by
  induction n with
  | zero =>
    have he (g : ArrayK 0 K) : hadamard g = g := by rw [← Op.had_run]; rfl
    simp [he]
  | succ n ih =>
    have h (g : ArrayK (n+1) K) (b : Fin 2) :
        hadamard g ∘ joinBit b = hadamard (g ∘ joinBit 0) +
          ((-1:K)^b.val) • hadamard (g ∘ joinBit 1) := by
      funext y
      change hadamard g (joinBit b y) = _
      rw [hadamard,sum_bits]
      simp [hadamard,Op.sign_join,mul_sum,mul_assoc]
    have lin (x y : ArrayK n K) (a : K) :
        hadamard (x + a • y) = hadamard x + a • hadamard y := by
      simpa only [add_comm,Op.had_run] using (Op.had n).linearity a y x
    funext x
    obtain ⟨⟨b,u⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).surjective x
    change (hadamard (hadamard f) ∘ joinBit b) u = _ * f (joinBit b u)
    rw [h,h,h,lin,lin,ih,ih]
    fin_cases b <;> simp [pow_succ] <;> ring

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem had_inverse (h : (2:K) ≠ 0) (f : ArrayK n K) :
    (Op.seq (Op.had n) (Op.scale ((2:K)^n)⁻¹)).run (hadamard f) = f := by
  rw [Op.run,Op.run,Op.had_run,had_twice,inv_smul_smul₀ (pow_ne_zero _ h)]

end PcpForPpad.Outer.Program
