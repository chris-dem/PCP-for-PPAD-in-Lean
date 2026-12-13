import Mathlib
import Cslib.Computability.Circuit.Boolean.Basic

/-!
# The two problems of the main theorem

Definitions of Section 2 and Appendix A of the paper, together with the two worked
examples.

* `EOLInstance`, `EOLCircuitInstance`: `End-of-Line`, with the successor and
  predecessor given by explicit Boolean circuits (cslib's De Morgan circuits).
* `Gate`, `Gate.Sat`: the nine gate types and their `ε`-satisfaction (Table 1).
* `GCircuit`: a generalized circuit with rational parameters in `[0,1]`.
* `GCircuit.encode`, `GCircuit.M`: the complete binary encoding of Appendix A and
  its length `M`; `encodeAssignment`, `encodeMesh`: the two formats of assignments.
* `GCircuit.Acceptable`: acceptable assignments (Definition 2.3).

The node list is written explicitly (one bit per node), as in the original
("an explicitly listed finite set of nodes"). This is what makes `|V| ≤ M` true;
writing only the number `|V|` in binary would let unused nodes cost nothing.
-/

namespace PcpForPpad

/-! ## `End-of-Line` -/

/-- Vertices of an `End-of-Line` instance: `n`-bit strings.

Auxiliary. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- An `End-of-Line` instance given by its successor and predecessor maps. The
circuit form is `EOLCircuitInstance`; the endpoint lemmas need only the maps.

Paper: `def:eol`.

[Definition 2.1 (End-of-Line), p. 7](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=7) -/
structure EOLInstance (n : ℕ) where
  S : Word n → Word n
  P : Word n → Word n

namespace EOLInstance

variable {n : ℕ} (I : EOLInstance n)

/-- The source promise: `0` is a source with a successor.

Paper: `def:eol`.

[Definition 2.1 (End-of-Line), p. 7](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=7) -/
def Promise : Prop := I.P 0 = 0 ∧ I.S 0 ≠ 0 ∧ I.P (I.S 0) = 0

/-- A solution is a nonzero vertex without a consistent successor or predecessor.

Paper: `def:eol`.

[Definition 2.1 (End-of-Line), p. 7](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=7) -/
def IsSolution (v : Word n) : Prop := v ≠ 0 ∧ (I.P (I.S v) ≠ v ∨ I.S (I.P v) ≠ v)

end EOLInstance

open Cslib.Circuits in
/-- An `End-of-Line` instance as in Definition 2.1: two explicitly listed Boolean
circuits `S, P : {0,1}ⁿ → {0,1}ⁿ` over AND, OR, NOT (cslib's De Morgan basis,
fan-in at most two, unrestricted fan-out).

Paper: `def:eol`, `thm:main`.

[Definition 2.1 (End-of-Line), p. 7](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=7)
[Theorem 2.7 (Quasilinear PCP for PPAD), p. 9](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=9) -/
structure EOLCircuitInstance (n : ℕ) where
  S : Circuit Boolean.signature n n
  P : Circuit Boolean.signature n n

namespace EOLCircuitInstance

open Cslib.Circuits

variable {n : ℕ} (I : EOLCircuitInstance n)

/-- The maps computed by the two circuits.

Paper: `def:eol`.

[Definition 2.1 (End-of-Line), p. 7](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=7) -/
def toEOL : EOLInstance n :=
  ⟨I.S.eval Boolean.interpretation, I.P.eval Boolean.interpretation⟩

/-- The source promise, for the maps the circuits compute.

Paper: `def:eol`.

[Definition 2.1 (End-of-Line), p. 7](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=7) -/
def Promise : Prop := I.toEOL.Promise

/-- A solution of the circuit instance.

Paper: `def:eol`.

[Definition 2.1 (End-of-Line), p. 7](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=7) -/
def IsSolution (v : Word n) : Prop := I.toEOL.IsSolution v

end EOLCircuitInstance

/-! ## Gates and their semantics -/

/-- A gate of a generalized circuit with parameters in `P` on node set `V`. The last
argument is the output node. Circuits use `P = ℚ`; the semantics use `P = ℝ`.

Paper: `def:gcircuit`, `tab:gates`.

[Definition 2.3 (Generalized circuit), p. 8](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=8)
[Table 1, p. 9](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=9) -/
inductive Gate (P : Type*) (V : Type*) where
  | const (α : P) (z : V)
  | scale (α : P) (a z : V)
  | copy (a z : V)
  | add (a b z : V)
  | sub (a b z : V)
  | less (a b z : V)
  | or (a b z : V)
  | and (a b z : V)
  | not (a z : V)
  deriving DecidableEq

namespace Gate

variable {P P' V : Type*}

/-- The output node.

Auxiliary. -/
def out : Gate P V → V
  | const _ z | scale _ _ z | copy _ z | add _ _ z | sub _ _ z
  | less _ _ z | or _ _ z | and _ _ z | not _ z => z

/-- The parameters of a gate (one for Constant and Scale, none otherwise).

Auxiliary. -/
def params : Gate P V → List P
  | const α _ | scale α _ _ => [α]
  | _ => []

/-- Change the parameter type (used to read a rational gate as a real one).

Auxiliary. -/
def map (f : P → P') : Gate P V → Gate P' V
  | const α z => const (f α) z
  | scale α a z => scale (f α) a z
  | copy a z => copy a z
  | add a b z => add a b z
  | sub a b z => sub a b z
  | less a b z => less a b z
  | or a b z => or a b z
  | and a b z => and a b z
  | not a z => not a z

lemma out_map (f : P → P') (g : Gate P V) : (g.map f).out = g.out := by
  cases g <;> rfl

lemma params_map (f : P → P') (g : Gate P V) : (g.map f).params = g.params.map f := by
  cases g <;> rfl

/-- `ε`-satisfaction (Table 1). Comparison thresholds are strict, Boolean ones weak.

Paper: `def:gcircuit`, `tab:gates`.

[Definition 2.3 (Generalized circuit), p. 8](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=8)
[Table 1, p. 9](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=9) -/
def Sat (ε : ℝ) (x : V → ℝ) : Gate ℝ V → Prop
  | const α z => |x z - α| ≤ ε
  | scale α a z => |x z - α * x a| ≤ ε
  | copy a z => |x z - x a| ≤ ε
  | add a b z => |x z - min (x a + x b) 1| ≤ ε
  | sub a b z => |x z - max (x a - x b) 0| ≤ ε
  | less a b z => (x a < x b - ε → 1 - ε ≤ x z) ∧ (x b + ε < x a → x z ≤ ε)
  | or a b z => ((1 - ε ≤ x a ∨ 1 - ε ≤ x b) → 1 - ε ≤ x z) ∧
      ((x a ≤ ε ∧ x b ≤ ε) → x z ≤ ε)
  | and a b z => ((1 - ε ≤ x a ∧ 1 - ε ≤ x b) → 1 - ε ≤ x z) ∧
      ((x a ≤ ε ∨ x b ≤ ε) → x z ≤ ε)
  | not a z => (x a ≤ ε → 1 - ε ≤ x z) ∧ (1 - ε ≤ x a → x z ≤ ε)

/-- A rational gate read as a real one.

Auxiliary. -/
abbrev toReal (g : Gate ℚ V) : Gate ℝ V := g.map (fun q : ℚ => (q : ℝ))

end Gate

/-! ## Generalized circuits -/

/-- A generalized circuit (Definition 2.2): nodes `0, …, numNodes - 1`, a nonempty
list of gates with rational parameters in `[0,1]`, each node the output of at most
one gate. Cycles and unrestricted fan-out are allowed.

Paper: `def:gcircuit`, `thm:main`.

[Definition 2.3 (Generalized circuit), p. 8](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=8)
[Theorem 2.7 (Quasilinear PCP for PPAD), p. 9](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=9) -/
structure GCircuit where
  numNodes : ℕ
  gates : List (Gate ℚ (Fin numNodes))
  gates_ne_nil : gates ≠ []
  params_mem : ∀ g ∈ gates, ∀ α ∈ g.params, 0 ≤ α ∧ α ≤ 1
  outputs_nodup : (gates.map Gate.out).Nodup

/-! ## The binary encoding of Appendix A -/

/-- Little-endian binary digits of `n`, computed with `fuel` steps.

Auxiliary. -/
def bitsLE : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 2 == 1) :: bitsLE fuel (n / 2)

/-- The binary digits of `n`, most significant first; `0` is the single digit `0`.

Auxiliary. -/
def binDigits (n : ℕ) : List Bool := if n = 0 then [false] else (bitsLE n n).reverse

/-- The self-delimiting code of Appendix A: every binary digit written twice, then
the end marker `01`.

Paper: `ex:encoding`.

[Example A.1 (Encoding a small circuit), p. 72](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=72) -/
def selfDelim (n : ℕ) : List Bool := (binDigits n).flatMap (fun b => [b, b]) ++ [false, true]

/-- A rational in `[0,1]` as numerator and denominator.

Paper: `ex:encoding`.

[Example A.1 (Encoding a small circuit), p. 72](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=72) -/
def encodeRat (α : ℚ) : List Bool := selfDelim α.num.toNat ++ selfDelim α.den

/-- The 4-bit type codes: Constant `0000`, Scale `0001`, Copy `0010`, Add `0011`,
Subtract `0100`, Less `0101`, Or `0110`, And `0111`, Not `1000`.

Paper: `ex:encoding`.

[Example A.1 (Encoding a small circuit), p. 72](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=72) -/
def Gate.typeCode {P V : Type*} : Gate P V → List Bool
  | .const _ _ => [false, false, false, false]
  | .scale _ _ _ => [false, false, false, true]
  | .copy _ _ => [false, false, true, false]
  | .add _ _ _ => [false, false, true, true]
  | .sub _ _ _ => [false, true, false, false]
  | .less _ _ _ => [false, true, false, true]
  | .or _ _ _ => [false, true, true, false]
  | .and _ _ _ => [false, true, true, true]
  | .not _ _ => [true, false, false, false]

/-- One gate: its type code, its node indices (inputs, then output), then the
numerator and denominator of its parameter.

Paper: `ex:encoding`.

[Example A.1 (Encoding a small circuit), p. 72](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=72) -/
def Gate.encode {n : ℕ} (g : Gate ℚ (Fin n)) : List Bool :=
  g.typeCode ++
  match g with
  | .const α z => selfDelim z ++ encodeRat α
  | .scale α a z => selfDelim a ++ selfDelim z ++ encodeRat α
  | .copy a z | .not a z => selfDelim a ++ selfDelim z
  | .add a b z | .sub a b z | .less a b z | .or a b z | .and a b z =>
      selfDelim a ++ selfDelim b ++ selfDelim z

namespace GCircuit

variable (G : GCircuit)

/-- The complete encoding: the node list (one `1` per node, then `0`), then the
gates in order.

Paper: `def:gcircuit`, `ex:encoding`.

[Definition 2.3 (Generalized circuit), p. 8](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=8)
[Example A.1 (Encoding a small circuit), p. 72](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=72) -/
def encode : List Bool :=
  List.replicate G.numNodes true ++ [false] ++ G.gates.flatMap Gate.encode

/-- The encoding length `M` of Definition 2.2.

Paper: `def:gcircuit`, `thm:main`.

[Definition 2.3 (Generalized circuit), p. 8](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=8)
[Theorem 2.7 (Quasilinear PCP for PPAD), p. 9](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=9) -/
def M : ℕ := G.encode.length

/-- The node list alone already costs one bit per node: `|V| < M`.

Paper: `def:gcircuit`.

[Definition 2.3 (Generalized circuit), p. 8](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=8) -/
theorem numNodes_lt_M : G.numNodes < G.M := by
  simp [M, encode]

/-- The number of gates that an assignment `x` fails to `ε`-satisfy.

Paper: `def:acceptable`.

[Definition 2.5 (Acceptable assignment), p. 8](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=8) -/
noncomputable def failedCount (ε : ℝ) (x : Fin G.numNodes → ℝ) : ℕ := by
  classical
  exact (G.gates.filter fun g => !decide (g.toReal.Sat ε x)).length

end GCircuit

/-- An assignment written value by value, each as numerator and denominator.

Paper: `def:acceptable`.

[Definition 2.5 (Acceptable assignment), p. 8](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=8) -/
def encodeAssignment (x : List ℚ) : List Bool := x.flatMap encodeRat

/-- An assignment on the mesh `(1/q)ℤ`, written as the common denominator `q`
followed by the numerators in node order.

Paper: `lem:totality`, `ex:encoding`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56)
[Example A.1 (Encoding a small circuit), p. 72](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=72) -/
def encodeMesh (q : ℕ) (ks : List ℕ) : List Bool := selfDelim q ++ ks.flatMap selfDelim

namespace GCircuit

variable (G : GCircuit)

/-- An acceptable assignment (Definition 2.3): rational values in `[0,1]`, total
encoding length at most `p(M)`, and at most a `δ` fraction of the gates not
`ε`-satisfied.

Paper: `def:acceptable`, `thm:main`.

[Definition 2.5 (Acceptable assignment), p. 8](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=8)
[Theorem 2.7 (Quasilinear PCP for PPAD), p. 9](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=9) -/
def Acceptable (ε δ : ℝ) (p : Polynomial ℕ) (x : Fin G.numNodes → ℚ) : Prop :=
  (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
  (encodeAssignment (List.ofFn x)).length ≤ p.eval G.M ∧
  (G.failedCount ε (fun v => (x v : ℝ)) : ℝ) ≤ δ * G.gates.length

end GCircuit

/-! ## The input length of an `End-of-Line` instance

The circuits are written out in full, in the same self-delimiting format as generalized
circuits: the numbers of inputs, outputs and gates, then every gate (a 3-bit operation
code and its argument wires), then the output wires. A wire is `0` and an input index,
or `1` and a gate index.
-/

section EOLEncoding

open Cslib.Circuits

/-- The 3-bit code of a De Morgan operation: `000`, `001` for the constants `0`, `1`,
then `010` Not, `011` And, `100` Or.

Auxiliary. -/
def boolOpCode : Boolean.Op → List Bool
  | .const false => [false, false, false]
  | .const true => [false, false, true]
  | .not => [false, true, false]
  | .and => [false, true, true]
  | .or => [true, false, false]

/-- A wire: `0` and the input index, or `1` and the gate index.

Auxiliary. -/
def encodeWire {i g : ℕ} : Wire i g → List Bool
  | .input k => false :: selfDelim k
  | .gate k => true :: selfDelim k

/-- One gate: its operation code, then its argument wires.

Auxiliary. -/
def encodeLine {i g : ℕ} (l : Line Boolean.signature i g) : List Bool :=
  boolOpCode l.op ++ (List.ofFn fun j => encodeWire (l.wires j)).flatten

/-- The complete description of a De Morgan circuit with `n` inputs and `m` outputs.

Paper: `def:eol`.

[Definition 2.1 (End-of-Line), p. 7](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=7) -/
def encodeBoolCircuit {n m : ℕ} (c : Circuit Boolean.signature n m) : List Bool :=
  selfDelim n ++ selfDelim m ++ selfDelim c.size ++
    c.program.foldl (fun acc l => acc ++ encodeLine l) [] ++
    (List.ofFn fun j => encodeWire (c.outputs j)).flatten

namespace EOLCircuitInstance

variable {n : ℕ} (I : EOLCircuitInstance n)

/-- The full description of an instance: both circuits.

Paper: `def:eol`.

[Definition 2.1 (End-of-Line), p. 7](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=7) -/
def encode : List Bool := encodeBoolCircuit I.S ++ encodeBoolCircuit I.P

/-- The input length `N`.

Paper: `def:eol`, `thm:main`.

[Definition 2.1 (End-of-Line), p. 7](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=7)
[Theorem 2.7 (Quasilinear PCP for PPAD), p. 9](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=9) -/
def N : ℕ := I.encode.length

/-- Every instance has input length `N ≥ 2`.

Paper: `def:eol`.

[Definition 2.1 (End-of-Line), p. 7](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=7) -/
theorem two_le_N : 2 ≤ I.N := by
  have h : 2 ≤ (selfDelim n).length := by simp [selfDelim]
  simp only [N, encode, encodeBoolCircuit, List.length_append] at h ⊢
  omega

end EOLCircuitInstance

end EOLEncoding

/-! ## The worked examples -/

/-- The circuit of Example 2.4: `Constant(3/4; 0)`, `Add(0, 2; 1)`, `Not(1; 2)`.
(The parameter is written `mkRat 3 4`, which is `3/4`, so that `decide` can evaluate
its numerator and denominator.)

Paper: `ex:small`.

[Example 2.4 (A small circuit), p. 8](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=8) -/
abbrev exSmall : GCircuit where
  numNodes := 3
  gates := [.const (mkRat 3 4) 0, .add 0 2 1, .not 1 2]
  gates_ne_nil := by simp
  params_mem := by decide
  outputs_nodup := by decide

/-- The assignment `x = (3/4, 3/4, 0)` of Example 2.4.

Paper: `ex:small`.

[Example 2.4 (A small circuit), p. 8](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=8) -/
def exSmallX : Fin 3 → ℚ := ![3 / 4, 3 / 4, 0]

/-- **Example 2.4.** `x = (3/4, 3/4, 0)` `ε`-satisfies all three gates for every
`0 ≤ ε < 1/4`; the Not gate holds vacuously.

Paper: `ex:small`.

[Example 2.4 (A small circuit), p. 8](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=8) -/
theorem ex_small_sat {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 4) :
    ∀ g ∈ exSmall.gates, g.toReal.Sat ε (fun v => (exSmallX v : ℝ)) := by
  have hq : ((mkRat 3 4 : ℚ) : ℝ) = 3 / 4 := by
    rw [Rat.mkRat_eq_div]; push_cast; norm_num
  intro g hg
  rw [show exSmall.gates = [.const (mkRat 3 4) 0, .add 0 2 1, .not 1 2] from rfl] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp only [Gate.toReal, Gate.map, Gate.Sat, hq, exSmallX]
    norm_num; exact h0
  · simp only [Gate.toReal, Gate.map, Gate.Sat, exSmallX]
    norm_num; exact h0
  · simp only [Gate.toReal, Gate.map, Gate.Sat, exSmallX]
    norm_num
    constructor <;> intro h <;> linarith

/-- **Example A.1.** The complete encoding of the circuit of Example 2.4 has
`M = 58` bits, and its assignment in mesh format, `q = 400; 300, 300, 0`, has `64`
bits.

Paper: `ex:encoding`.

[Example A.1 (Encoding a small circuit), p. 72](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=72) -/
theorem ex_encoding_length : exSmall.M = 58 ∧ (encodeMesh 400 [300, 300, 0]).length = 64 := by
  decide

end PcpForPpad
