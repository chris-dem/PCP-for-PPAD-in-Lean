import PcpForPpadFormalizationAndCleanup.Outer.Programs.Radix

namespace PcpForPpad.Outer.Program
open Finset
variable {n : ℕ} {K : Type} [Field K]

/-- Auxiliary. -/
def dft (ζ : K) (f : ArrayK n K) (x : Address n) :=
  ∑ y, ζ^(val x * val y) * f y

namespace Op

/-- Auxiliary. -/
def stages : (m : ℕ) → K → Op m K
  | 0, _ => keep
  | m+1, ζ => seq ((stages m (ζ^2)).rename Fin.succ) (butterfly ζ)

/-- Auxiliary. -/
def fft (n : ℕ) (ζ : K) : Op n K := seq (stages n ζ) (permute Fin.revPerm)

lemma twiddle {ζ : K} (hz : ζ^(2^(n+1)) = 1) (b c : Fin 2) (x y : Address n) :
    ζ^(revVal (joinBit b x) * val (joinBit c y)) =
      ζ^(revVal (joinBit b x) * c.val) * (ζ^2)^(revVal x * val y) := by
  rw [val_join,rev_join,show (b.val * 2^n + revVal x) * (c.val + 2 * val y) =
    (b.val * 2^n + revVal x) * c.val + (2 * (revVal x * val y) + 2^(n+1)*(b.val*val y))
    by ring]
  rw [pow_add,pow_add,pow_mul ζ (2^(n+1)),hz,one_pow,mul_one,pow_mul ζ 2]

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem stages_run (n : ℕ) (ζ : K) (hz : ζ^(2^n) = 1) (f : ArrayK n K) (x : Address n) :
    (stages n ζ).run f x = ∑ y, ζ^(revVal x * val y) * f y := by
  induction n generalizing ζ with
  | zero =>
    rw [Fintype.sum_unique]
    have he : x = default := Subsingleton.elim _ _
    simp [stages,run,rev_sum,he]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    have h2 : (ζ^2)^(2^n) = 1 := by rw [← pow_mul,← pow_succ']; exact hz
    obtain ⟨⟨b,u⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).surjective x
    change (stages (n+1) ζ).run f (joinBit b u) =
      ∑ y, ζ^(revVal (joinBit b u)*val y) * f y
    rw [stages,run,butterfly_run,raise_run,raise_run,ih _ h2,ih _ h2,sum_bits]
    simp only [twiddle hz,Fin.val_zero,Fin.val_one,mul_zero,mul_one,pow_zero,one_mul,
      Function.comp_apply,mul_sum,mul_assoc]

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem fft_run (n : ℕ) (ζ : K) (hz : ζ^(2^n) = 1) (f : ArrayK n K) :
    (fft n ζ).run f = dft ζ f := by
  funext x
  have he : revVal (x ∘ Fin.revPerm) = val x := by
    unfold revVal
    congr 1
    funext j
    simp
  rw [fft,run,permute_run,stages_run _ _ hz,he]
  rfl

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem fft_size (n : ℕ) (ζ : K) : (fft n ζ).size ≤ n^2 + 22*n := by
  have h (m : ℕ) (z : K) : (stages m z).size ≤ m^2+10*m := by
    induction m generalizing z with
    | zero => simp [stages,size]
    | succ m ih =>
      have := ih (z^2)
      simp only [stages,size,size_rename,butterfly,copyBit,mask,phase,allBits,
        size_diag,List.length_finRange]
      nlinarith
  exact (Nat.add_le_add (h n ζ) (permute_size (K := K) (n := n) Fin.revPerm)).trans_eq (by ring)

end Op
end PcpForPpad.Outer.Program
