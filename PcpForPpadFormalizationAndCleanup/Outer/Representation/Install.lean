import PcpForPpadFormalizationAndCleanup.Outer.Representation.Interface
import PcpForPpadFormalizationAndCleanup.Outer.Representation.Bounds

namespace PcpForPpad.Outer.Evolution
open Cslib.Algorithms.Lean Polynomial
noncomputable section

/-- Only fields left to the port and physical circuit constructions.
Paper: `lem:outer-install`.

[Final Version, Decoder contracts, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
structure Backend (s b : ℕ) where
  lastBit : ℕ
  lastCopy : ℕ
  port : Word b → Word (lastBit+1)
  decodePort : Word (lastBit+1) → TimeM ℕ (Word b)
  build : TimeM ℕ GCircuit
  address : (Fin 4 × Fin (s+1) × Fin (lastBit+1)) × Fin (lastCopy+1) → Fin build.ret.numNodes
  readTime : (Fin build.ret.numNodes → ℚ) → ℕ

variable {n : ℕ} (I : EOLCircuitInstance n)

/-- Paper: `lem:outer-install`.

[Final Version, Decoder contracts, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
structure Core where
  d : ℕ
  lastSite : ℕ
  bits : ℕ
  encode : Word (Macro.bits I+(d+1)) → Fin (lastSite+1) → Word bits
  decode : (Fin (lastSite+1) → Word bits) → TimeM ℕ (Word (Macro.bits I+(d+1)))

/-- Paper: `lem:outer-install`.

[Final Version, Decoder contracts, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
def Core.install (x : Core I) (y : Backend x.lastSite x.bits) : InstanceData I where
  l := ⟨Macro.bits I,Macro.bits I+(x.d+1),x.bits,x.lastSite,y.lastBit,y.lastCopy⟩
  graph := Macro.graph I
  outer := extend x.d (Macro.graph I)
  extract := Macro.extract I
  project := project _ _
  raw := x.encode
  recover := x.decode
  port := y.port
  decodePort := y.decodePort
  build := y.build
  address := y.address
  readTime := y.readTime

/-- Auxiliary. -/
def budgets (u : UniformBounds) (radius : ℝ) (cost : Polynomial ℕ) : UniformBounds :=
  { u with
    rawRadius := radius
    recoverCost := cost
    projectCost := 96*X
    extractCost := Macro.extractPoly }

/-- Paper: `lem:outer-install`.

[Final Version, Decoder contracts, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
def Core.Certified (x : Core I) (radius : ℝ) (cost : Polynomial ℕ) :=
  (∀ v w, v ≠ w → radius ≤ relDist (x.encode v) (x.encode w)) ∧
  (∀ v z, relDist z (x.encode v) < radius → (x.decode z).ret = v) ∧
  (∀ z, (x.decode z).time ≤ cost.eval I.N) ∧
  ∀ (u : UniformBounds) (y : Backend x.lastSite x.bits),
    MacrographSpec (budgets u radius cost) (x.install I y) ∧
    OuterRepresentationSpec (budgets u radius cost) (x.install I y)

variable {G D U K : Type} [Field K] [DecidableEq K] [Fintype G] [Nonempty G]
  [Fintype D] [Nonempty D] [Fintype U] {d s m a : ℕ}
  (R : Raw G D U K (Macro.bits I) (d+1) s m a) {l δ : ℝ}

/-- Paper: `lem:outer-install`.

[Final Version, Decoder contracts, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
def makeCore (pad B : ℕ) (δ : ℝ) : Core I :=
  ⟨d,s,bitBound m+pad,R.encode pad,R.decode pad B ⌈δ/2 * Fintype.card D⌉₊⟩

/-- Paper: `lem:outer-install`.

[Final Version, Decoder contracts, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem certified (h : R.Laws l δ) (pad B : ℕ) (cost : Polynomial ℕ)
    (hc : R.cost pad B ≤ cost.eval I.N) :
    (makeCore I R pad B δ).Certified I (δ/4) cost := by
  refine ⟨fun _ _ => R.distance pad h,R.decode_exact pad h B,
    fun z => (R.decode_cost pad B _ z).trans hc,fun u y => ⟨?_,?_⟩⟩
  · exact macrograph_of_build I _ _ rfl HEq.rfl HEq.rfl le_rfl
  · exact outer_of_build I R h B pad _ _ rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl
      HEq.rfl HEq.rfl le_rfl hc (by simp [budgets])

end
end PcpForPpad.Outer.Evolution
