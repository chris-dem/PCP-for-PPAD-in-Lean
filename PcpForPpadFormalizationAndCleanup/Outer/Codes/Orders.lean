import PcpForPpadFormalizationAndCleanup.Outer.Codes.Quartic
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Cayley

namespace PcpForPpad.Outer.Listing
open Walk
noncomputable section

variable {V G U K : Type} [Field K]

/-- Auxiliary. -/
def tagOrder (c : ℕ) := bool.pair (bool.pair (fin c))

/-- Auxiliary. -/
def torus (s : ℕ) [NeZero s] : Listing (Torus s) := (residues s).pair (residues s)

/-- Auxiliary. -/
def baseOrder (t : ℕ) := (fin t).maps (bool.pair (fin 8))

variable {r : ℕ} (L : IndexGroup r)

/-- Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def smallGroup : Listing L.H := by
  classical
  exact (factor L.a).pair ((factor L.b).pair (factor L.c))

/-- Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def bits : Listing L.Bit := by
  classical
  exact (points L.a).sum ((points L.b).sum (points L.c))

/-- Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def sites : Listing (Gamma L.perm) :=
  let v := ((bits L).maps (residues 2)).pair (smallGroup L)
  ⟨_,v.get.trans (standard L.perm).symm⟩

/-- Auxiliary. -/
def curry (V G U K : Type) [Field K] :
    (V × G × U → K) ≃ₗ[K] (V → G → U → K) where
  toFun x v g u := x (v,g,u)
  invFun x i := x i.1 i.2.1 i.2.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Scalarize with the elementary coordinate vectors in the specified
product order, including both the group site and the matrix entry.
Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def basis (K : Type) [Field K] (v : Listing V) (g : Listing G) (u : Listing U) :
    Module.Basis (Fin (Module.finrank K (V → G → U → K))) K (V → G → U → K) :=
  let e := (v.pair (g.pair u)).get
  let _ := Fintype.ofEquiv _ e
  let b := ((Pi.basisFun K (V × G × U)).reindex e.symm).map (curry V G U K)
  let eq := Module.finrank_eq_card_basis b
  b.reindex (finCongr ((Fintype.card_fin _).symm.trans eq.symm))

/-- Auxiliary. -/
def first {D : Type} (x : Listing V) (y : Listing D) (h : x.size ≤ y.size) : V ↪ D :=
  (x.get.symm.toEmbedding.trans (Fin.castLEEmb h)).trans y.get.toEmbedding

end
end PcpForPpad.Outer.Listing
