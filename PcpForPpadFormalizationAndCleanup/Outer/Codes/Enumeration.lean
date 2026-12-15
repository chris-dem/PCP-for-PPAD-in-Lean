import PcpForPpadFormalizationAndCleanup.Outer.Codes.Group
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Padding

namespace PcpForPpad.Outer
open Matrix MatrixGroups
noncomputable section

/-- A fixed order for public finite searches.
Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
structure Listing (X : Type) where
  size : ℕ
  get : Fin size ≃ X

namespace Listing
variable {X Y : Type}

/-- Auxiliary. -/
def fin (n : ℕ) : Listing (Fin n) := ⟨n,Equiv.refl _⟩

/-- Auxiliary. -/
def residues (p : ℕ) [NeZero p] : Listing (ZMod p) :=
  ⟨p,(ZMod.finEquiv p).toEquiv⟩

/-- Auxiliary. -/
def pair (x : Listing X) (y : Listing Y) : Listing (X × Y) :=
  ⟨x.size*y.size,finProdFinEquiv.symm.trans (Equiv.prodCongr x.get y.get)⟩

/-- Auxiliary. -/
def sum (x : Listing X) (y : Listing Y) : Listing (X ⊕ Y) :=
  ⟨x.size+y.size,finSumFinEquiv.symm.trans (Equiv.sumCongr x.get y.get)⟩

/-- Auxiliary. -/
def maps (x : Listing X) (y : Listing Y) : Listing (X → Y) :=
  ⟨y.size^x.size,finFunctionFinEquiv.symm.trans (Equiv.arrowCongr x.get y.get)⟩

/-- Auxiliary. -/
def quotient [DecidableEq Y] (x : Listing X) (f : X → Y) (hf : Function.Surjective f) :
    Listing Y :=
  let l := List.ofFn (f ∘ x.get)
  ⟨l.dedup.length,Equiv.ofBijective l.dedup.get
    ⟨fun _ _ => (l.nodup_dedup.get_inj_iff).mp,fun y => List.get_of_mem
      (List.mem_dedup.mpr (List.mem_ofFn.mpr ((hf.comp x.get.surjective) y)))⟩⟩

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem size_eq [Fintype X] (x : Listing X) : x.size = Fintype.card X := by
  simpa using Fintype.card_congr x.get

variable (p : ℕ) [Fact p.Prime]

/-- Auxiliary. -/
def pglOf (x : Fin 2 → Fin 2 → ZMod p) : Factor p :=
  if h : (Matrix.of x).det ≠ 0 then
    ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) h) else 1

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem pgl_surjective : Function.Surjective (pglOf p) := by
  intro g
  obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective g
  have hn : A.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse A.inv_val
  refine ⟨A.val,?_⟩
  unfold pglOf
  split
  · exact congrArg ProjGenLinGroup.mk (Units.ext rfl)
  · rename_i h
    exact False.elim (h hn)

/-- Auxiliary. -/
def project (x : Fin 2 → ZMod p) : Point p :=
  if h : x ≠ 0 then Projectivization.mk _ x h else
    Projectivization.mk _ (fun _ => 1) (by intro e; exact one_ne_zero (congrFun e 0))

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem project_surjective : Function.Surjective (project p) := by
  refine Projectivization.ind fun v hv => ?_
  exact ⟨v,by simp [project,hv]⟩

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
def factor [DecidableEq (Factor p)] : Listing (Factor p) :=
  quotient ((fin 2).maps ((fin 2).maps (residues p))) _ (pgl_surjective p)

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
def points [DecidableEq (Point p)] : Listing (Point p) :=
  quotient ((fin 2).maps (residues p)) _ (project_surjective p)

/-- Charge all equality tests in duplicate elimination, including the
scan over possible scalar multiples of a two-by-two matrix or a vector.
Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
def projectiveTables [DecidableEq (Factor p)] [DecidableEq (Point p)] :
    Cslib.Algorithms.Lean.TimeM ℕ (Listing (Factor p) × Listing (Point p)) :=
  ⟨(factor p,points p), (p^4+p^2+1)^2 * (p+1) * 1024 * (bitBound p)^2⟩

/-- Paper: `lem:outer-group`.

[Final Version, Projective blocks and coordinates, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem projective_budget [DecidableEq (Factor p)] [DecidableEq (Point p)]
    {r : ℕ} (h : p ≤ r) :
    (projectiveTables p).time ≤ (r^4+r^2+1)^2 * (r+1) * 1024 * (r+1)^2 := by
  have hb : bitBound p ≤ r + 1 := Nat.clog_le_of_le_pow
    ((Nat.add_le_add_right h 2).trans (r+1).lt_two_pow_self)
  simp only [projectiveTables]
  gcongr

end Listing
end
end PcpForPpad.Outer
