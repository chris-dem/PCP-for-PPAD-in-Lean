import PcpForPpadFormalizationAndCleanup.Main
import PcpForPpadFormalizationAndCleanup.Foundations.Hamming
import PcpForPpadFormalizationAndCleanup.Foundations.EncodingBounds

/-! # Finite data shared by the six interfaces
The decoder uses only the computational part. The analysis can supply real points,
operators and estimators later, without changing program evaluation.
-/
namespace PcpForPpad

open Cslib.Algorithms.Lean

/-- Paper: `def:interfaces`.

[Final Version, Data and laws, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure PathData (k : ℕ) where
  valid : Word k → Bool
  source : Word k
  prev : Word k → Option (Word k)
  next : Word k → Option (Word k)

/-- Auxiliary. Exclude the public source even when it has a missing edge. -/
def PathData.endpoint {k : ℕ} (g : PathData k) (v : Word k) : Prop :=
  g.valid v ∧ v ≠ g.source ∧ (g.prev v = none ∨ g.next v = none)

/-- Capacities for sites, port bits and replicas are given by their predecessors.
Paper: `def:interfaces`.

[Final Version, Data and laws, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure Layout where
  macroBits : ℕ
  labelBits : ℕ
  symbolBits : ℕ
  lastSite : ℕ
  lastBit : ℕ
  lastCopy : ℕ

namespace Layout
/-- Auxiliary. -/
abbrev Site (l : Layout) := Fin (l.lastSite + 1)
/-- Auxiliary. -/
abbrev Bit (l : Layout) := l.Site × Fin (l.lastBit + 1)
/-- Auxiliary. -/
abbrev Copy (l : Layout) := Fin (l.lastCopy + 1)
/-- Auxiliary. -/
abbrev Label (l : Layout) := Word l.labelBits
/-- Auxiliary. -/
abbrev Symbol (l : Layout) := Word l.symbolBits
/-- Auxiliary. -/
abbrev State (l : Layout) := Rep (Fin 4 × l.Bit) l.Copy
end Layout

/-- Paper: `def:interfaces`.

[Final Version, Data and laws, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure InstanceData {n : ℕ} (I : EOLCircuitInstance n) where
  l : Layout
  graph : PathData l.macroBits
  outer : PathData l.labelBits
  extract : Word l.macroBits → TimeM ℕ (Word n)
  project : l.Label → TimeM ℕ (Word l.macroBits)
  raw : l.Label → l.Site → l.Symbol
  recover : (l.Site → l.Symbol) → TimeM ℕ l.Label
  port : l.Symbol → Word (l.lastBit + 1)
  decodePort : Word (l.lastBit + 1) → TimeM ℕ l.Symbol
  build : TimeM ℕ GCircuit
  address : (Fin 4 × l.Bit) × l.Copy → Fin build.ret.numNodes
  readTime : (Fin build.ret.numNodes → ℚ) → ℕ

variable {n : ℕ} {I : EOLCircuitInstance n}

/-- Analysis witnesses, absent from the decoder.
Paper: `def:interfaces`.

[Final Version, Data and laws, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure AnalysisData (d : InstanceData I) where
  point : d.l.Label → Base d.l.Bit
  field : Base d.l.Bit → Base d.l.Bit
  estimate : d.l.State → d.l.State
  A : d.l.State →ₗ[ℝ] d.l.State

namespace InstanceData
variable (d : InstanceData I)

/-- Paper: `def:read`.

[Final Version, Rational decoder, p. 9](../../paper/PCP-for-PPAD-final.pdf#page=9) -/
def binary (w : d.l.Label) : d.l.Bit → Bool :=
  fun i => d.port (d.raw w i.1) i.2

/-- Auxiliary. Read the stored coordinates in physical units. -/
noncomputable def physical (x : Fin d.build.ret.numNodes → ℝ) : d.l.State :=
  WithLp.toLp 2 fun i => 3 * x (d.address i) - 1

lemma physical_inCube (x : Fin d.build.ret.numNodes → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : inCube (d.physical x) := by
  intro i
  change -1 ≤ 3 * x (d.address i) - 1 ∧ 3 * x (d.address i) - 1 ≤ 2
  obtain ⟨hl, hu⟩ := hx (d.address i)
  constructor <;> linarith

/-- Paper: `def:read`.

[Final Version, Rational decoder, p. 9](../../paper/PCP-for-PPAD-final.pdf#page=9) -/
def readBits (x : Fin d.build.ret.numNodes → ℚ) : TimeM ℕ (d.l.Bit → Bool) :=
  ⟨fun i => decide ((1 : ℚ) / 2 ≤
    (∑ r : d.l.Copy, (3 * x (d.address ((0, i), r)) - 1)) / Fintype.card d.l.Copy), d.readTime x⟩

/-- Paper: `lem:read`.

[Final Version, Exact agreement, p. 9](../../paper/PCP-for-PPAD-final.pdf#page=9) -/
theorem readBits_eq (x : Fin d.build.ret.numNodes → ℚ) :
    (d.readBits x).ret = rounded (baseMean (d.physical fun i => x i)) := by
  funext i
  simp only [readBits, rounded, roundHalf, baseMean, physical, WithLp.ofLp_toLp]
  apply decide_eq_decide.mpr
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

/-- Paper: `def:read`.

[Final Version, Rational decoder, p. 9](../../paper/PCP-for-PPAD-final.pdf#page=9) -/
def blocks (y : d.l.Bit → Bool) : TimeM ℕ (d.l.Site → d.l.Symbol) :=
  ⟨fun i => (d.decodePort fun j => y (i, j)).ret,
    ∑ i, (d.decodePort fun j => y (i, j)).time⟩

/-- Paper: `def:read`.

[Final Version, Rational decoder, p. 9](../../paper/PCP-for-PPAD-final.pdf#page=9) -/
def decode (x : Fin d.build.ret.numNodes → ℚ) : TimeM ℕ (Word n) := do
  let y ← d.readBits x
  let u ← d.blocks y
  let v ← d.recover u
  let m ← d.project v
  d.extract m

/-- Auxiliary. The time bound must also cover assignments outside the promise. -/
def inputSize (x : Fin d.build.ret.numNodes → ℚ) :=
  I.N + (encodeAssignment (List.ofFn x)).length

end InstanceData

/-- Paper: `def:interfaces`.

[Final Version, Data and laws, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure UniformBounds where
  budget : BudgetInputs
  b : RationalBudgets
  τ : ℝ
  portRadius : ℝ
  rawRadius : ℝ
  C : ℕ
  a : ℕ
  B : ℕ
  d : ℕ
  buildCost : Polynomial ℕ
  readCost : Polynomial ℕ
  blockCost : Polynomial ℕ
  recoverCost : Polynomial ℕ
  projectCost : Polynomial ℕ
  extractCost : Polynomial ℕ

/-- Paper: `def:interfaces`.

[Final Version, Data and laws, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure AssemblyData where
  bounds : UniformBounds
  make : ∀ {n : ℕ} (I : EOLCircuitInstance n), InstanceData I

/-- Paper: `def:read`.

[Final Version, Rational decoder, p. 9](../../paper/PCP-for-PPAD-final.pdf#page=9) -/
def AssemblyData.toReduction (d : AssemblyData) : Reduction where
  R I := (d.make I).build
  D I x := (d.make I).decode x

end PcpForPpad
