import PcpForPpadFormalizationAndCleanup.Outer.Representation.Path
import PcpForPpadFormalizationAndCleanup.Outer.Representation.Raw

namespace PcpForPpad.Outer.Evolution
open Cslib.Algorithms.Lean
noncomputable section

/-- Auxiliary. -/
def project (k d : ℕ) (w : Word (k+(d+1))) : TimeM ℕ (Word k) :=
  ⟨(split k d w).1,k⟩

variable {n d s m a : ℕ} (I : EOLCircuitInstance n)
  {G D U K : Type} [Field K] [DecidableEq K] [Fintype G] [Nonempty G]
  [Fintype D] [Nonempty D] [Fintype U]
  (R : Raw G D U K (Macro.bits I) (d+1) s m a) {l δ : ℝ}

/-- The assembly interface consumes only path laws, projection and recovery.
The tester and local proposals have separate obligations.
Paper: `lem:outer-install`.

[Final Version, Decoder contracts, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem outer_of_build (h : R.Laws l δ) (B pad : ℕ) (u : UniformBounds) (x : InstanceData I)
    (hk : x.l.macroBits = Macro.bits I) (hd : x.l.labelBits = Macro.bits I+(d+1))
    (hs : x.l.lastSite = s) (hm : x.l.symbolBits = bitBound m+pad)
    (hg : HEq x.graph (Macro.graph I))
    (he : HEq x.outer (extend d (Macro.graph I)))
    (hp : HEq x.project (project (Macro.bits I) d))
    (hr : HEq x.raw (R.encode pad))
    (hv : HEq x.recover (R.decode pad B ⌈δ/2 * Fintype.card D⌉₊))
    (hδ : u.rawRadius ≤ δ/4) (hc : R.cost pad B ≤ u.recoverCost.eval I.N)
    (hj : 96*I.N ≤ u.projectCost.eval I.N) : OuterRepresentationSpec u x := by
  rcases x with ⟨⟨k,j,z,t,b,r⟩,g,o,ex,p,w,f,rest⟩
  dsimp only at hk hd hs hm hg he hp hr hv
  subst k j z t
  cases eq_of_heq hg
  cases eq_of_heq he
  cases eq_of_heq hp
  cases eq_of_heq hr
  cases eq_of_heq hv
  refine ⟨fun _ hI => paths d _ (Macro.paths I hI),?_,?_,?_,?_,?_⟩
  · intro _ _
    exact congrArg Prod.fst (unpack d (Macro.graph I).source 0)
  · intro _ hI v hh
    exact endpoint d _ (Macro.paths I hI) v hh
  · intro _ _ v _ y hy
    exact R.decode_exact pad h B v y (hy.trans_le hδ)
  · exact fun y => (R.decode_cost pad B _ y).trans hc
  · exact fun _ => (Macro.label_size I).2.trans hj

end
end PcpForPpad.Outer.Evolution
