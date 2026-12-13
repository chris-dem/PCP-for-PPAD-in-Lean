import PcpForPpadFormalizationAndCleanup.Macrograph.Labels
import PcpForPpadFormalizationAndCleanup.Macrograph.Local
import PcpForPpadFormalizationAndCleanup.Complexity.Primitives

/-! The table, source and actual successor are produced once. All subsequent
operations concern a single label. Time is charged in the model of Cost.lean. -/
namespace PcpForPpad
open Cslib.Algorithms.Lean
open Macro

namespace Macro
variable {n : ℕ} (I : EOLCircuitInstance n)

/-- Auxiliary. One pass over the gate list with schoolbook address arithmetic. -/
def scan := (I.N + 1) * (64 * (bitBound (height I) + 1)^2)

/-- Auxiliary. Two operand searches plus the comparison and destination. -/
def rowCharge := (2*height I + n + 4) * scan I + (13+4*bitBound (height I))

/-- Auxiliary. Budget for trying every cut and checking every terminal, and
two tapes of cells. Each trial can recompute both circuit traces. -/
def labelCharge := (height I+1) * (n+4) * (4*scan I + rowCharge I) + 2*bits I

/-- Auxiliary. -/
abbrev Rows := Vector (Record.Code (bitBound (height I))) (4*height I)

/-- Auxiliary. -/
def rows : TimeM ℕ (Rows I) :=
  Charged.enumerate fun s => ⟨table I s, rowCharge I⟩

/-- Auxiliary. -/
def test (w : Word (bits I)) : TimeM ℕ Bool := ⟨validBit I w,labelCharge I⟩

/-- Paper: `lem:full`.

[Final Version, Complete macrograph, p. 15](../../paper/PCP-for-PPAD-final.pdf#page=15) -/
def extract (w : Word (bits I)) : TimeM ℕ (Word n) :=
  ⟨decode I (unpack I w), bits I + n*(width I + 2)⟩

/-- Auxiliary. -/
noncomputable def extractPoly : Polynomial ℕ :=
  96*Polynomial.X + Polynomial.X*(96*Polynomial.X+2)

/-- Substitute the uniform bounds for height, dimension, address and label
width into the three charges.
Paper: `lem:full`.

[Final Version, Complete macrograph, p. 15](../../paper/PCP-for-PPAD-final.pdf#page=15) -/
noncomputable def workPoly : Polynomial ℕ :=
  let x := Polynomial.X (R := ℕ)
  let h := 12*x
  let l := h+1
  let a := (x+1)*(64*(l+1)^2)
  let r := (2*h+x+4)*a+(13+4*l)
  let t := (h+1)*(x+4)*(4*a+r)+2*(96*x)
  4*h*r + t + t

end Macro

variable {n : ℕ} (I : EOLCircuitInstance n)

/-- Paper: `lem:full`.

[Final Version, Complete macrograph, p. 15](../../paper/PCP-for-PPAD-final.pdf#page=15) -/
def buildMacrograph : TimeM ℕ (PathData (bits I) × Rows I × Word (bits I)) := do
  let rs ← rows I
  let g ← (⟨graph I, labelCharge I⟩ : TimeM ℕ (PathData (bits I)))
  let next ← (⟨(g.next g.source).getD g.source, labelCharge I⟩ : TimeM ℕ (Word (bits I)))
  return (g,rs,next)

lemma extract_bound (w : Word (bits I)) :
    (extract I w).time ≤ extractPoly.eval I.N := by
  have hn := I.size_bound
  have hb := (label_size I).2
  have hw : width I ≤ 96*I.N := by unfold bits at hb; omega
  simp [extract,extractPoly]
  gcongr; omega

/-- Paper: `lem:full`.

[Final Version, Complete macrograph, p. 15](../../paper/PCP-for-PPAD-final.pdf#page=15) -/
theorem macrograph_cost :
    (buildMacrograph I).time ≤ workPoly.eval I.N ∧
    (∀ w, (test I w).time ≤ workPoly.eval I.N) ∧
    ∀ w, (extract I w).time ≤ extractPoly.eval I.N := by
  have hh := height_bound I
  have hb := (label_size I).2
  have hn : n ≤ I.N := by have := I.size_bound; omega
  have hl : bitBound (height I) ≤ 12*I.N+1 := (bitBound_linear _).trans (by omega)
  have he : (buildMacrograph I).time ≤ workPoly.eval I.N := by
    have hr : (rows I).time = 4*height I * rowCharge I := by
      simp [rows,Charged.enumerate]
    change (rows I).time + (labelCharge I + (labelCharge I + 0)) ≤ _
    rw [hr]
    rw [add_zero,← add_assoc]
    simp only [workPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,labelCharge,rowCharge,scan]
    gcongr
  refine ⟨he,fun _ => le_trans ?_ he,extract_bound I⟩
  change labelCharge I ≤ (rows I).time + (labelCharge I + (labelCharge I + 0))
  omega

/-- Full local interface for revised Lemma 7.6. A frame index is always the
start of the directed edge, including for a reverse proposal.
Paper: `lem:full`.

[Final Version, Complete macrograph, p. 15](../../paper/PCP-for-PPAD-final.pdf#page=15) -/
structure FullMacrographSpec
    (M : TimeM ℕ (PathData (bits I) × Rows I × Word (bits I))) : Prop where
  paths : PathLaws M.ret.1
  source : M.ret.1.source = pack I (Macro.source I)
  successor : M.ret.1.next M.ret.1.source = some M.ret.2.2
  answer : ∀ w, M.ret.1.endpoint w → I.IsSolution (extract I w).ret
  degrees : ∀ x, M.ret.1.valid x → M.ret.1.next x ≠ some x ∧
    (M.ret.1.next x ≠ none ∨ M.ret.1.prev x ≠ none) ∧
    ∀ a b, M.ret.1.valid a → M.ret.1.valid b →
      M.ret.1.next a = some x → M.ret.1.next b = some x → a = b
  validity : ∀ w, (test I w).ret = M.ret.1.valid w ∧
    (M.ret.1.valid w ↔ pack I (unpack I w) = w ∧ Valid I (unpack I w))
  localValidity : ∀ p k, k ≤ height I → ∀ b, Requirements I p k b ↔ At I p k b
  neighbors : ∀ d w y, (if d then M.ret.1.next else M.ret.1.prev) w = some y ↔
    enabled I d (unpack I w) ∧ pack I (proposal I d (unpack I w)) = y
  reciprocal : ∀ u v, Valid I u → Valid I v →
    (proposal I true u = v ↔ proposal I false v = u)
  localRule : ∀ v, Valid I v → ∀ d, ∃ s : Fin (4*height I),
    s.val = (if d then v.1 else Macro.dec I v.1) ∧
    let r := Record.parse (M.ret.2.1.get s)
    let w := if d then r.write else !r.write
    r.apply v.2 w = (proposal I d v).2 ∧ (r.accept v.2 w ↔ Valid I (proposal I d v))
  edits : ∀ (K : Type) [Field K] (r : Record) (b : Body) (w : Bool),
    embed (K := K) (r.apply b w) = embed b + r.vector (r.symbol b w)
  load : ∀ p j k a s t,
    ((record I p j).arg s = some a → (record I p k).arg t = some a →
      channel I p j = channel I p k → j = k) ∧
    ((record I p j).cmp = some a → (record I p k).cmp = some a → j = k)
  layout : n < height I ∧ (∃ l, height I = 2^l) ∧ height I ≤ 12*I.N ∧
    bits I = 4*height I + Nat.clog 2 (4*height I) ∧ bits I ≤ 96*I.N
  tables : (∀ s, Record.parse (M.ret.2.1.get s) = frameRecord I s) ∧
    Fintype.card (Record.Code (bitBound (height I))) = 2 ^ (13+4*bitBound (height I)) ∧
    13+4*bitBound (height I) ≤ 73*bitBound I.N
  cost : M.time ≤ workPoly.eval I.N ∧ (∀ w, (test I w).time ≤ workPoly.eval I.N) ∧
    ∀ w, (extract I w).time ≤ extractPoly.eval I.N

/-- Revised Lemma 7.6.
Paper: `lem:full`.

[Final Version, Complete macrograph, p. 15](../../paper/PCP-for-PPAD-final.pdf#page=15) -/
theorem full_macrograph (hn : 0 < n) (hp : I.Promise) :
    FullMacrographSpec I (buildMacrograph I) := by
  have laws := paths I hp
  have get (s) : ((buildMacrograph I).ret.2.1.get s) = table I s := by
    exact (Charged.enumerate_spec (fun i => ⟨table I i,rowCharge I⟩)
      (B := rowCharge I) (fun _ => le_rfl)).1 s
  refine {
    paths := laws
    source := rfl
    successor := ?_
    answer := extract_solution I hp
    degrees := degrees I
    validity := fun w => ⟨rfl, validBit_iff I w⟩
    localValidity := fun p _ hk => requirements_iff I p hk
    neighbors := ?_
    reciprocal := fun _ _ => reciprocity I
    localRule := ?_
    edits := fun _ _ => additive
    load := fun p _ _ _ _ _ => multiplicity I p
    layout := ⟨?_, ?_, height_bound I, label_size I⟩
    tables := ⟨fun s => by rw [get]; exact (table_spec I).1 s, (table_spec I).2⟩
    cost := macrograph_cost I }
  · change (graph I).next (graph I).source =
      some (((graph I).next (graph I).source).getD (graph I).source)
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp laws.outgoing
    rw [hx]; rfl
  · intro d w y
    cases d <;> exact neighbor_some I _ w y
  · intro v h d
    obtain ⟨s,hs,he⟩ := table_action I h d
    refine ⟨s,hs,?_⟩
    rw [get]
    exact ⟨he.1,he.2.trans (local_edges I d h).1.symm⟩
  · have := (fits I Direction.forward ⟨n-1,by omega⟩).1
    unfold start at this
    simp only at this
    unfold height; omega
  · unfold height span
    exact ⟨_+1,by rw [pow_succ', mul_comm]⟩

/-- Install the graph and extractor in any assembly with the same label width.
No promise is needed for the cost clause.
Paper: `lem:full`.

[Final Version, Complete macrograph, p. 15](../../paper/PCP-for-PPAD-final.pdf#page=15) -/
theorem macrograph_of_build (u : UniformBounds) (d : InstanceData I)
    (hk : d.l.macroBits = bits I) (hg : HEq d.graph (buildMacrograph I).ret.1)
    (he : HEq d.extract (extract I)) (hu : extractPoly.eval I.N ≤ u.extractCost.eval I.N) :
    MacrographSpec u d := by
  have install {k : ℕ} (g : PathData k) (f : Word k → TimeM ℕ (Word n))
      (h : k = bits I) (h₁ : HEq g (buildMacrograph I).ret.1) (h₂ : HEq f (extract I)) :
      (0 < n → I.Promise → PathLaws g) ∧
      (0 < n → I.Promise → ∀ w, g.endpoint w → I.IsSolution (f w).ret) ∧
      ∀ w, (f w).time ≤ u.extractCost.eval I.N := by
    subst k
    rw [eq_of_heq h₁,eq_of_heq h₂]
    exact ⟨fun hn hp => (full_macrograph I hn hp).paths,
      fun hn hp => (full_macrograph I hn hp).answer,fun w => (extract_bound I w).trans hu⟩
  obtain ⟨a,b,c⟩ := install _ _ hk hg he
  exact ⟨a,b,c⟩

end PcpForPpad
