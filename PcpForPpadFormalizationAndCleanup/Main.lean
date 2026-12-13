import PcpForPpadFormalizationAndCleanup.Problems
import PcpForPpadFormalizationAndCleanup.Cost
import PcpForPpadFormalizationAndCleanup.Cited

/-!
# The statement of the main theorem

`MainStatement red` is Theorem 2.7 for the reduction `red`: a map `R` from
`End-of-Line` instances to generalized circuits, and a decoder `D` from assignments
back to `End-of-Line` solutions, both written in the cost monad `TimeM ℕ`
(see `Cost.lean` for the cost model).

**Why the statement is about a given reduction.** Without its cost bounds, Theorem 2.7
would be trivial. `R` could output a fixed one-gate circuit, and `D` could ignore the
assignment and search all `2ⁿ` vertices for a solution, which exists by the parity
argument. All the content is in the polynomial bounds on the costs of `R` and `D`.
Since cslib's cost annotations are trusted (`Cost.lean`), "there is a reduction whose
annotated cost is polynomial" says nothing. The main theorem is therefore proved for
one explicit, inspectable reduction, built in this library from the paper's
constructions.
-/

namespace PcpForPpad

open Cslib.Algorithms.Lean

/-- A reduction from `End-of-Line` to generalized circuits, with its decoder. `R` maps
an instance to a circuit; `D` maps an instance and an assignment of its circuit to a
vertex. Both carry cost annotations.

Paper: `thm:main`.

[Theorem 2.7 (Quasilinear PCP for PPAD), p. 9](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=9) -/
structure Reduction where
  R : ∀ {n : ℕ}, EOLCircuitInstance n → TimeM ℕ GCircuit
  D : ∀ {n : ℕ} (I : EOLCircuitInstance n), (Fin (R I).ret.numNodes → ℚ) → TimeM ℕ (Word n)

/-- **Theorem 2.7 (Quasilinear PCP for PPAD)** for the reduction `red`. There are
rational constants `0 < ε < 1/10` and `0 < δ < 1`, integers `A > 0` and `b`, and a
polynomial `p` such that:

* (i) totality: every generalized circuit has an acceptable assignment;
* (ii) quasilinear size: `M(R(I)) ≤ A · N · ⌈log₂(N + 2)⌉ᵇ`;
* (iii) efficient reduction: `R` costs at most a polynomial in `N`;
* (iv) robust decoding: for every instance satisfying the source promise and every
  acceptable assignment `x` of `R(I)`, `D(I, x)` is a solution, at a cost polynomial
  in `N` plus the encoding length of `x`.

The constants do not depend on the instance.

Paper: `thm:main`.

[Theorem 2.7 (Quasilinear PCP for PPAD), p. 9](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=9) -/
def MainStatement (red : Reduction) : Prop :=
  ∃ (ε δ : ℚ) (A b : ℕ) (p : Polynomial ℕ),
    0 < ε ∧ ε < 1 / 10 ∧ 0 < δ ∧ δ < 1 ∧ 0 < A ∧
    -- (i) totality
    (∀ G : GCircuit, ∃ x, G.Acceptable ε δ p x) ∧
    -- (ii) quasilinear size
    (∀ {n : ℕ} (I : EOLCircuitInstance n),
      (red.R I).ret.M ≤ A * I.N * Nat.clog 2 (I.N + 2) ^ b) ∧
    -- (iii) the reduction runs in polynomial time
    (∃ q : Polynomial ℕ, ∀ {n : ℕ} (I : EOLCircuitInstance n), (red.R I).time ≤ q.eval I.N) ∧
    -- (iv) robust decoding: correctness
    (∀ {n : ℕ} (I : EOLCircuitInstance n), 0 < n → I.Promise →
      ∀ x, (red.R I).ret.Acceptable ε δ p x → I.IsSolution (red.D I x).ret) ∧
    -- (iv) robust decoding: the decoder runs in polynomial time
    (∃ q : Polynomial ℕ, ∀ {n : ℕ} (I : EOLCircuitInstance n) x,
      (red.D I x).time ≤ q.eval (I.N + (encodeAssignment (List.ofFn x)).length))

end PcpForPpad
