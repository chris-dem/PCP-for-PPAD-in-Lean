import PcpForPpadFormalizationAndCleanup.Outer.Programs.Selectors

namespace PcpForPpad.Outer.Evolution
open Program Finset
noncomputable section

variable {H I K : Type} [Group H] [Fintype I] [DecidableEq I] [Field K]
  (ρ : H →* Equiv.Perm I) {n : ℕ} (e : Fin n ≃ I)

/-- Auxiliary. -/
def reorder : Bits I ≃ Address n := (number e).trans digit.symm

omit [Fintype I] [DecidableEq I] in
lemma reorder_apply (x : Bits I) (i : Fin n) : reorder e x i = asFin (x (e i)) := by
  simp [reorder,number]

omit [DecidableEq I] in
lemma change_basis (x y : Bits I) :
    walsh K x y = walsh K (binary (reorder e x)) (binary (reorder e y)) := by
  have he : dotBit x y = dotBit (binary (reorder e x)) (binary (reorder e y)) := by
    symm
    apply Fintype.sum_equiv e
    intro i
    simp only [binary,reorder_apply]
    rfl
  rw [walsh,walsh,he]

/-- A table before focusing, stored as the Walsh transform in every H fiber.
Paper: `lem:preparation`.

[Final Version, Local evolution, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
def table (D : ArrayK n K) (k : Gamma ρ) :=
  hadamard D (reorder e (coords ρ k).1)

/-- Paper: `lem:preparation`.

[Final Version, Local evolution, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem table_coeff (h : (2:K) ≠ 0) (D : ArrayK n K) (u : H) (ν : Bits I) :
    Program.coeff ρ K ν (table ρ e D) u = D (reorder e ν) := by
  have hs : (∑ z, walsh K ν z • table ρ e D ((coords ρ).symm (z,u))) =
      hadamard (hadamard D) (reorder e ν) := by
    apply Fintype.sum_equiv (reorder e)
    intro z
    rw [change_basis e]
    simp [table]
  have hc : Fintype.card (Bits I) = 2^n := (Fintype.card_congr (reorder e)).trans
    (by simp [Address])
  rw [Program.coeff,hs,had_twice,hc]
  simp [h]

/-- Every center reads the same addressed value. The selected mode
also works on an arbitrary table of public routing data.
Paper: `lem:preparation`.

[Final Version, Local evolution, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem critical_read (h : (2:K) ≠ 0) (D : ArrayK n K) (j : Address n) (k : Gamma ρ) :
    let ν := (reorder e).symm j
    walsh K ν (coords ρ k).1 *
      pinpoint ρ K e (rankAt e ν) (table ρ e D) k = D j := by
  intro ν
  rw [single_mode ρ K _ _ e h,mode,table_coeff ρ e h,smul_eq_mul,← mul_assoc,
    ← walsh_add,twice]
  simp [ν,walsh,dotBit]

end
end PcpForPpad.Outer.Evolution
