import PcpForPpadFormalizationAndCleanup

open PcpForPpad

-- The two premises must remain visible, even when the kernel axiom audit passes.
example : ∀ D : AssemblyData, AssemblyLaws D → BrouwerCube → MainStatement D.toReduction :=
  main_of_interfaces

example : ∀ p : BudgetInputs, ∃ b, BudgetConditions p b := rational_budgets_satisfiable

example : binDigits 0 = [false] ∧ (selfDelim 0).length = 4 ∧
    (binDigits 8).length = 4 ∧ (selfDelim 8).length = 10 := by decide

example : exSmall.M = 58 ∧ (encodeMesh 400 [300, 300, 0]).length = 64 := ex_encoding_length

-- A tie is high. This checks the actual decoder with a constant assignment,
-- regardless of the replica count and the address map.
example {n} {I : EOLCircuitInstance n} (d : InstanceData I) (i : d.l.Bit) :
    (d.readBits fun _ => 1 / 2).ret i = true := by
  simp only [InstanceData.readBits, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    decide_eq_true_eq]
  have hc : (0 : ℚ) < Fintype.card d.l.Copy := by positivity
  rw [le_div_iff₀ hc]
  exact le_of_eq (by ring)

-- One entirely corrupted row out of four, all other bits unchanged.
example : relDist (fun ij : Fin 4 × Fin 2 => decide (ij.1 = 0)) (fun _ => false) = 1/4 := by
  unfold relDist
  rw [show (Finset.univ.filter (fun ij : Fin 4 × Fin 2 =>
    decide (ij.1 = 0) ≠ false)).card = 2 by decide]
  norm_num

example : Gate.Sat (1/8) (fun _ : Unit => (1/2 : ℝ)) (.less () () ()) := by
  norm_num [Gate.Sat]

example : ¬ Gate.Sat (1/8) (fun _ : Unit => (1/8 : ℝ)) (.not () ()) := by
  norm_num [Gate.Sat]

#print axioms PcpForPpad.main_of_interfaces
#print axioms PcpForPpad.rational_budgets_satisfiable
#print axioms PcpForPpad.GCircuit.quasilinear
#print axioms PcpForPpad.decoding_of_cone_bounds_in_cube
