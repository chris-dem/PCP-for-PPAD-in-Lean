import PcpForPpadFormalizationAndCleanup.Interfaces.Contracts

/-! # Conditional assembly of the four clauses for the very same reduction -/
namespace PcpForPpad

open Cslib.Algorithms.Lean

variable (D : AssemblyData) (h : AssemblyLaws D) {n : ℕ} (I : EOLCircuitInstance n)

include h

/-- Apply analytic soundness to every real assignment within the failure budget.
Paper: `lem:real`.

[Final Version, Real recovery, p. 9](../../paper/PCP-for-PPAD-final.pdf#page=9) -/
theorem real_recovery (hn : 0 < n) (hp : I.Promise)
    (z : Fin (D.make I).build.ret.numNodes → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hf : ((D.make I).build.ret.failedCount D.bounds.b.ε z : ℝ) ≤
      (D.bounds.b.δ : ℝ) * (D.make I).build.ret.gates.length) :
    ∃ w, (D.make I).outer.endpoint w ∧
      relDist (rounded (baseMean ((D.make I).physical z))) ((D.make I).binary w) <
        D.bounds.portRadius * D.bounds.rawRadius / 2 := by
  obtain ⟨a, hg, ha, hr⟩ := h.analysis I hn hp
  have hx := (D.make I).physical_inCube z hz
  obtain ⟨w, hw, hdist⟩ := decoding_of_cone_bounds_in_cube h.budgets hr.mixing
    _ _ _ hg.first a.field hg.displacement _ hx _ (ha.accuracy _ hx) (hr.cones z hz hf)
  exact ⟨w, hw, hdist.trans_lt h.radius⟩

/-- Paper: `lem:recover`.

[Final Version, Solution recovery, p. 9](../../paper/PCP-for-PPAD-final.pdf#page=9) -/
theorem decode_correct (hn : 0 < n) (hp : I.Promise)
    (x : Fin (D.make I).build.ret.numNodes → ℚ) {p : Polynomial ℕ}
    (hx : (D.make I).build.ret.Acceptable D.bounds.b.ε D.bounds.b.δ p x) :
    I.IsSolution ((D.make I).decode x).ret := by
  have hz : ∀ i, (0 : ℝ) ≤ x i ∧ (x i : ℝ) ≤ 1 := fun i => by exact_mod_cast hx.1 i
  obtain ⟨w, he, hd⟩ := real_recovery D h I hn hp (fun i => x i) hz hx.2.2
  rw [← InstanceData.readBits_eq] at hd
  let d := D.make I
  have hb : relDist (d.blocks (d.readBits x).ret).ret (d.raw w) < D.bounds.rawRadius :=
    recover_blocks (d.raw w) d.port (fun z => (d.decodePort z).ret) (d.readBits x).ret
      h.port_pos h.raw_pos ((h.port I).decode hn hp) hd
  have hw := (h.outer I).recover hn hp w he.1 _ hb
  simp only [InstanceData.decode, TimeM.ret_bind]
  rw [hw]
  exact (h.macrograph I).solution hn hp _ ((h.outer I).endpoint hn hp w he)

/-- Paper: `lem:cost`.

[Final Version, Annotated decoder time, p. 9](../../paper/PCP-for-PPAD-final.pdf#page=9) -/
theorem decode_time (x : Fin (D.make I).build.ret.numNodes → ℚ) :
    ((D.make I).decode x).time ≤
      (D.bounds.readCost + (D.bounds.blockCost + (D.bounds.recoverCost +
        (D.bounds.projectCost + D.bounds.extractCost)))).eval ((D.make I).inputSize x) := by
  have hl : I.N ≤ (D.make I).inputSize x := Nat.le_add_right _ _
  simp only [InstanceData.decode, TimeM.time_bind, Polynomial.eval_add]
  exact Nat.add_le_add ((h.resources I).read x) (Nat.add_le_add
    (((h.port I).cost _).trans (Polynomial.eval_mono _ hl)) (Nat.add_le_add
    (((h.outer I).recover_cost _).trans (Polynomial.eval_mono _ hl)) (Nat.add_le_add
    (((h.outer I).project_cost _).trans (Polynomial.eval_mono _ hl))
    (((h.macrograph I).cost _).trans (Polynomial.eval_mono _ hl)))))

/-- Conditional only. Both construction laws and cube totality are explicit inputs.
Paper: `thm:conditional`.

[Final Version, Conditional assembly, p. 9](../../paper/PCP-for-PPAD-final.pdf#page=9) -/
theorem main_of_interfaces (hB : BrouwerCube) : MainStatement D.toReduction := by
  have b := h.budgets
  have hδ : (0 : ℝ) ≤ D.bounds.b.δ := by exact_mod_cast b.delta_pos.le
  obtain ⟨p, htot⟩ := exists_acceptable hB b.eps_pos b.eps_small hδ
  let u := D.bounds
  refine ⟨u.b.ε, u.b.δ, u.C * (10 + 6 * (u.C + 3 + u.a) + u.B), u.a + (u.d + 1), p,
    b.eps_pos, b.eps_small, b.delta_pos, b.delta_small, Nat.mul_pos h.C_pos (by omega), htot,
    ?_, ⟨u.buildCost, fun J => (h.resources J).build⟩, ?_,
    ⟨u.readCost + (u.blockCost + (u.recoverCost + (u.projectCost + u.extractCost))),
      fun J x => decode_time D h J x⟩⟩
  · intro m J
    exact (D.make J).build.ret.quasilinear J.two_le_N (h.resources J).volume
      (h.resources J).parameters
  · intro m J hm hp x hx
    exact decode_correct D h J hm hp x hx

end PcpForPpad
