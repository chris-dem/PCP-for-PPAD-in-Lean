import PcpForPpadFormalizationAndCleanup.Outer.Programs.Permute

namespace PcpForPpad.Outer.Program
open Finset
variable {n : ℕ} {K : Type} [Field K]

/-- Auxiliary. -/
def digit : Address n ≃ Fin (2^n) := finFunctionFinEquiv

/-- Auxiliary. -/
def val (x : Address n) : ℕ := (digit x).val

/-- Auxiliary. -/
def revVal (x : Address n) : ℕ := val (x ∘ Fin.revPerm)

/-- Auxiliary. -/
def joinBit (b : Fin 2) (x : Address n) : Address (n+1) := Fin.cons b x

@[simp] lemma join_zero (b : Fin 2) (x : Address n) : joinBit b x 0 = b := by simp [joinBit]
@[simp] lemma join_succ (b : Fin 2) (x : Address n) (i : Fin n) : joinBit b x i.succ = x i := by
  simp [joinBit]

lemma val_sum (x : Address n) : val x = ∑ i : Fin n, (x i).val * 2^i.val := rfl

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem val_join (b : Fin 2) (x : Address n) : val (joinBit b x) = b.val + 2*val x := by
  simp [val_sum,Fin.sum_univ_succ,pow_succ',mul_left_comm,Finset.mul_sum]

lemma rev_sum (x : Address n) : revVal x = ∑ i : Fin n, (x i).val * 2^i.rev.val := by
  unfold revVal
  rw [val_sum]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem rev_join (b : Fin 2) (x : Address n) :
    revVal (joinBit b x) = b.val * 2^n + revVal x := by
  rw [rev_sum,Fin.sum_univ_succ,rev_sum]
  simp [Fin.rev_succ]

lemma sum_bits (f : ArrayK (n+1) K) :
    ∑ y, f y = (∑ x, f (joinBit 0 x)) + ∑ x, f (joinBit 1 x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)) f,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  rfl

namespace Op

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem raise_run (p : Op n K) (f : ArrayK (n+1) K) (b : Fin 2) (x : Address n) :
    (p.rename Fin.succ).run f (joinBit b x) = p.run (f ∘ joinBit b) x := by
  refine congrFun (slice Fin.succ (joinBit b) (join_succ b) ?_ p f) x
  intro y i
  funext j
  cases j using Fin.cases with
  | zero => simp [toggle,Ne.symm (Fin.succ_ne_zero i)]
  | succ j => simp [toggle]

/-- Auxiliary. -/
def copyBit (b : Fin 2) : Op (n+1) K :=
  add (mask 0 b) (seq (flip 0) (mask 0 (b+1)))

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem copyBit_run (b a : Fin 2) (f : ArrayK (n+1) K) (x : Address n) :
    (copyBit b).run f (joinBit a x) = f (joinBit b x) := by
  have ht : toggle 0 (joinBit a x) = joinBit (a+1) x := by
    funext j
    cases j using Fin.cases <;> simp [toggle]
  simp only [copyBit,mask,run,Pi.add_apply,join_zero,Function.comp_apply,ht]
  fin_cases a <;> fin_cases b <;> norm_num

/-- Auxiliary. -/
def phase (ζ : K) : Op n K :=
  allBits fun i b => ζ^(b.val * 2^i.rev.val)

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem phase_run (ζ : K) (f : ArrayK n K) (x : Address n) :
    (phase ζ).run f x = ζ^revVal x * f x := by
  rw [phase,allBits_run,rev_sum,Finset.prod_pow_eq_pow_sum]

/-- Combine the two subtransforms in parallel. The two possible outputs
are distinguished by the new high bit of the reversed frequency.
Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
def butterfly (ζ : K) : Op (n+1) K :=
  add (copyBit 0) (seq (copyBit 1)
    (seq (weight 0 fun b => ζ^(b.val*2^n)) ((phase ζ).rename Fin.succ)))

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem butterfly_run (ζ : K) (f : ArrayK (n+1) K) (b : Fin 2) (x : Address n) :
    (butterfly ζ).run f (joinBit b x) =
      f (joinBit 0 x) + ζ^revVal (joinBit b x) * f (joinBit 1 x) := by
  simp only [butterfly,run,Pi.add_apply,copyBit_run,raise_run,phase_run,Function.comp_apply,
    join_zero,rev_join,pow_add]
  ring

end Op
end PcpForPpad.Outer.Program
