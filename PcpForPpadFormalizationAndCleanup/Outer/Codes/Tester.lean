import PcpForPpadFormalizationAndCleanup.Outer.Codes.WireTest

namespace PcpForPpad.Outer

variable {V D U C K : Type} [Field K] [DecidableEq K] [Fintype D] [Fintype U]
  [Fintype C] {n : ℕ}

/-- Auxiliary. -/
def tableTest (A B : LocalCode D K) (z : Table D U K) : Bool :=
  (decide (∀ i u, ∀ r ∈ B.checks, ∑ j, r j * z i j u = 0)) &&
    (decide (∀ j u, ∀ r ∈ A.checks, ∑ i, r i * z i j u = 0))

/-- Auxiliary. -/
def lineTest (A : Direction V D U K) (J : Set D) [DecidablePred (· ∈ J)]
    (z : Grid V D U K) (v : V) : Bool :=
  decide (∃ s : Part, (s = 0 ∨ s = A.flip 0) ∧ ∃ j : D, j ∈ J ∧ ∃ k : D, k ∈ J ∧
    (fun i => z (s,v) i j) ≠ fun i => z (s,v) i k)

/-- Auxiliary. -/
def edgeTest (A : Direction V D U K) (z : Grid V D U K) (v : Part × V) : Bool :=
  decide (∃ i, z v i ≠ fun j => A.pull v.1 i (z (A.flip v.1,A.step v.1 i v.2) i j))

variable (S : Square V D U K) (J : Set D) [DecidablePred (· ∈ J)]

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
def testCentre (z : Grid V D U K) (v : V) : Bool :=
  (decide (∃ s, tableTest (S.A.code s) (S.B.code s) (z (s,v)) = false ∨
    edgeTest S.A z (s,v) = true ∨ edgeTest S.B (transposed z) (s,v) = true)) ||
    lineTest S.A J z v || lineTest S.B J (transposed z) v

omit [Fintype C] in
lemma table_iff (A B : LocalCode D K) (z : Table D U K) :
    tableTest A B z = false ↔ ¬ localTable A B z := by
  rw [Bool.eq_false_iff,Ne]
  simp only [tableTest,Bool.and_eq_true,decide_eq_true_eq,localTable,LocalCode.joint,LocalCode.valid]

omit [Fintype C] in
/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem testCentre_iff (z : Grid V D U K) (v : V) :
    testCentre S J z v ↔ v ∈ S.jointReject J z := by
  rw [testCentre,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  simp only [decide_eq_true_eq,table_iff,edgeTest,lineTest,or_assoc,
    Square.jointReject,Square.reject,Square.duplicateErrors,Direction.mismatch,Direction.lineError,
    Set.mem_union,Set.mem_ofPred,Repair.Checks.rejects,Sum.exists]
  rfl

variable (e : Alphabet D U C K ≃ Fin n) (pad : ℕ) (P : Walk V D)

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
def testWire (x : V → List Bool) (v : V) :=
  testCentre S J (receivedGrid e pad x) v || (unpack e pad (x v)).isNone ||
    decide (∃ i, (receive e pad x v).2 ≠ (receive e pad x (P i v)).2)

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem testWire_iff (x : V → List Bool) (v : V) :
    testWire S J e pad P x v ↔ v ∈ wireReject e pad P S J x := by
  simp only [testWire,Bool.or_eq_true,decide_eq_true_eq,testCentre_iff,Option.isNone_iff_eq_none,
    wireReject,Set.mem_union,Set.mem_ofPred]

end PcpForPpad.Outer
