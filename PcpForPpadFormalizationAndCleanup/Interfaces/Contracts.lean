import PcpForPpadFormalizationAndCleanup.Interfaces.Data

/-! # The portions of the construction interfaces consumed by assembly

The stronger local properties of each implementation (testers, tape loads,
gadget loss, etc.) are obligations along the route to these contracts.
-/
namespace PcpForPpad

/-- Paper: `def:interfaces`.

[Final Version, Data and laws, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure PathLaws {k : ℕ} (g : PathData k) : Prop where
  source_valid : g.valid g.source
  start : g.prev g.source = none
  outgoing : (g.next g.source).isSome
  forward : ∀ u v, g.valid u → g.next u = some v → g.valid v ∧ g.prev v = some u
  backward : ∀ u v, g.valid v → g.prev v = some u → g.valid u ∧ g.next u = some v

variable {n : ℕ} {I : EOLCircuitInstance n} (u : UniformBounds) (d : InstanceData I)

/-- Phase 2, boundary endpoints of the simulated circuit.
Paper: `spec:macro`.

[Final Version, Macrograph contract, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure MacrographSpec : Prop where
  paths : 0 < n → I.Promise → PathLaws d.graph
  solution : 0 < n → I.Promise → ∀ w, d.graph.endpoint w → I.IsSolution (d.extract w).ret
  cost : ∀ w, (d.extract w).time ≤ u.extractCost.eval I.N

/-- Phases 5 and 6, including exact recovery of the extended label.
Paper: `spec:outer`.

[Final Version, Outer contract, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure OuterRepresentationSpec : Prop where
  paths : 0 < n → I.Promise → PathLaws d.outer
  source : 0 < n → I.Promise → (d.project d.outer.source).ret = d.graph.source
  endpoint : 0 < n → I.Promise → ∀ w, d.outer.endpoint w → d.graph.endpoint (d.project w).ret
  recover : 0 < n → I.Promise → ∀ w, d.outer.valid w → ∀ z,
    relDist z (d.raw w) < u.rawRadius → (d.recover z).ret = w
  recover_cost : ∀ z, (d.recover z).time ≤ u.recoverCost.eval I.N
  project_cost : ∀ w, (d.project w).time ≤ u.projectCost.eval I.N

/-- Phases 7–9, global block recovery. Local gadget correctness feeds the
physical cone estimates, independently of this decoding operation.
Paper: `spec:port`.

[Final Version, Port contract, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure PortSpec : Prop where
  decode : 0 < n → I.Promise → ∀ s z, relDist z (d.port s) < u.portRadius →
    (d.decodePort z).ret = s
  cost : ∀ y, (d.blocks y).time ≤ u.blockCost.eval I.N

variable (a : AnalysisData d)

/-- Phase 4. Only the base cube is in the domain of the displacement law.
Paper: `spec:geometry`.

[Final Version, Geometry contract, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure GeometrySpec : Prop where
  first : ∀ w, d.outer.endpoint w → ∀ i, a.point w (0, i) = bitR (d.binary w i)
  displacement : ∀ y, inCube y → FarFromEndpoints d.outer.endpoint a.point u.τ y →
    u.budget.c * u.b.β ≤ baseNorm (clipE (-1) 2 (y + (u.b.β : ℝ) • a.field y) - y)

/-- Phases 4 and 10. Accuracy of the ideal, empirically sampled answers.
Paper: `spec:access`.

[Final Version, Estimator contract, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure AccessSpec : Prop where
  accuracy : ∀ x, inCube x → FarFromEndpoints d.outer.endpoint a.point u.τ (baseMean x) →
    repNorm (a.estimate x - repeatVector d.l.Copy (a.field (baseMean x))) <
      u.budget.c * u.budget.κ / 100

/-- Phases 3 and 10. Quantify over real assignments and count gate occurrences.
Paper: `spec:robust`.

[Final Version, Physical circuit contract, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure RobustCircuitSpec : Prop where
  mixing : Mixing a.A u.budget.κ
  cones : ∀ z : Fin d.build.ret.numNodes → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
    (d.build.ret.failedCount u.b.ε z : ℝ) ≤ (u.b.δ : ℝ) * d.build.ret.gates.length →
    let x := d.physical z
    FarFromEndpoints d.outer.endpoint a.point u.τ (baseMean x) →
    ∃ failed unstable, ConeBounds u.budget u.b
      (x - clipE (-1) 2 (a.A x + (u.b.β : ℝ) • repeatVector d.l.Copy (a.field (baseMean x))))
      (a.estimate x) (repeatVector d.l.Copy (a.field (baseMean x))) failed unstable

/-- Phases 10 and 11. All input lengths, including zero and broken promises.
Paper: `spec:cost`.

[Final Version, Resource contract, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure ResourceLaws : Prop where
  volume : d.build.ret.numNodes + 1 + d.build.ret.gates.length ≤ u.C * I.N * bitBound I.N ^ u.a
  parameters : ∀ g ∈ d.build.ret.gates, ∀ q ∈ g.params,
    (encodeRat q).length ≤ u.B * bitBound I.N ^ u.d
  build : d.build.time ≤ u.buildCost.eval I.N
  read : ∀ x, (d.readBits x).time ≤ u.readCost.eval (d.inputSize x)

/-- Paper: `spec:assembly`.

[Final Version, Uniform assembly contract, p. 8](../../paper/PCP-for-PPAD-final.pdf#page=8) -/
structure AssemblyLaws (D : AssemblyData) : Prop where
  budgets : BudgetConditions D.bounds.budget D.bounds.b
  C_pos : 0 < D.bounds.C
  tau_pos : 0 < D.bounds.τ
  port_pos : 0 < D.bounds.portRadius
  raw_pos : 0 < D.bounds.rawRadius
  radius : 4 * (10 * D.bounds.τ) ^ 2 < D.bounds.portRadius * D.bounds.rawRadius / 2
  macrograph : ∀ {n} (I : EOLCircuitInstance n), MacrographSpec D.bounds (D.make I)
  outer : ∀ {n} (I : EOLCircuitInstance n), OuterRepresentationSpec D.bounds (D.make I)
  port : ∀ {n} (I : EOLCircuitInstance n), PortSpec D.bounds (D.make I)
  resources : ∀ {n} (I : EOLCircuitInstance n), ResourceLaws D.bounds (D.make I)
  analysis : ∀ {n} (I : EOLCircuitInstance n), 0 < n → I.Promise →
    ∃ a : AnalysisData (D.make I), GeometrySpec D.bounds (D.make I) a ∧
      AccessSpec D.bounds (D.make I) a ∧ RobustCircuitSpec D.bounds (D.make I) a

end PcpForPpad
