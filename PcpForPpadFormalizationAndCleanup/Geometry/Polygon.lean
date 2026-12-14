import PcpForPpadFormalizationAndCleanup.Geometry.Metric

namespace PcpForPpad
namespace Geo
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι]
variable {k : ℕ} {g : PathData k} {E : Word k → ι → Bool} {d : ℝ}

/-- The two extra graph conditions used by geometry.
Paper: `def:polygon`.

[Final Version, Encoded legs, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
def Regular (g : PathData k) : Prop :=
  PathLaws g ∧ ∀ u, g.valid u → g.next u ≠ some u ∧ (g.prev u ≠ none ∨ g.next u ≠ none)

/-- Paper: `def:polygon`.

[Final Version, Encoded legs, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
def Separated (g : PathData k) (E : Word k → ι → Bool) (d : ℝ) : Prop :=
  0 < d ∧ d ≤ 1 ∧ ∀ u v, g.valid u → g.valid v → u ≠ v → d^2 ≤ relDist (E u) (E v)

/-- Auxiliary. -/
inductive Kind | write | up | copy | down | enter
  deriving DecidableEq

/-- Auxiliary. -/
instance : Fintype Kind := ⟨{.write,.up,.copy,.down,.enter}, by intro a; cases a <;> simp⟩
open Kind

/-- Auxiliary. A pair of vertex names and two binary levels. -/
abbrev Key (k : ℕ) := Word k × Word k × Bool × Bool

/-- Paper: `def:polygon`.

[Final Version, Encoded legs, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
def embed (E : Word k → ι → Bool) (p : Key k) : Base ι :=
  WithLp.toLp 2 fun i => ![bits (E p.1) i.2, bits (E p.2.1) i.2,
    bitR p.2.2.1, 2 * bitR p.2.2.2] i.1

/-- Auxiliary. -/
abbrev Leg (k : ℕ) := Kind × Word k × Word k

namespace Leg

/-- Auxiliary. Store both incidences for symmetric arguments. -/
def edge (g : PathData k) (u v : Word k) : Prop :=
  g.valid u ∧ g.valid v ∧ g.next u = some v ∧ g.prev v = some u ∧ u ≠ v

lemma edge_of_next (h : Regular g) {u v} (hu : g.valid u) (he : g.next u = some v) :
    edge g u v := by
  obtain ⟨hv,hp⟩ := h.1.forward u v hu he
  exact ⟨hu,hv,he,hp,fun e => (h.2 u hu).1 (he.trans (congrArg some e.symm))⟩

/-- Auxiliary. -/
def valid (g : PathData k) (e : Leg k) : Prop :=
  if e.1 = enter then e.2.1 = g.source ∧ e.2.2 = g.source else edge g e.2.1 e.2.2

/-- Auxiliary. -/
def axis (e : Leg k) : Fin 4 := match e.1 with
  | write => 1 | up => 2 | copy => 0 | down => 2 | enter => 3

/-- Auxiliary. The incoming special vertical ends at the distinguished vertex. -/
def start (e : Leg k) : Key k :=
  let (a,u,v) := e
  match a with
  | write => (u,u,false,false)
  | up => (u,v,false,false)
  | copy => (u,v,true,false)
  | down => (v,v,true,false)
  | enter => (u,u,false,true)

/-- Auxiliary. -/
def finish (e : Leg k) : Key k :=
  let (a,u,v) := e
  match a with
  | write => (u,v,false,false)
  | up => (u,v,true,false)
  | copy => (v,v,true,false)
  | down => (v,v,false,false)
  | enter => (u,u,false,false)

/-- Auxiliary. -/
def key (e : Leg k) (b : Bool) := if b then e.finish else e.start

/-- Auxiliary. -/
def dir (E : Word k → ι → Bool) (e : Leg k) := embed E e.finish - embed E e.start

/-- Paper: `def:polygon`.

[Final Version, Encoded legs, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
def point (E : Word k → ι → Bool) (e : Leg k) (t : ℝ) :=
  embed E e.start + t • dir E e

variable {e f : Leg k}

lemma vertices (h : Regular g) (he : e.valid g) (b : Bool) :
    g.valid (e.key b).1 ∧ g.valid (e.key b).2.1 := by
  have := h.1.source_valid
  rcases e with ⟨a,u,v⟩
  cases a <;> cases b <;> simp [key,start,finish,valid,edge] at he ⊢ <;> grind

/-- Auxiliary. -/
def agree (p q : Key k) (b : Fin 4) :=
  (b ≠ 0 → p.1 = q.1) ∧ (b ≠ 1 → p.2.1 = q.2.1) ∧
  (b ≠ 2 → p.2.2.1 = q.2.2.1) ∧ (b ≠ 3 → p.2.2.2 = q.2.2.2)

lemma parallel (he : e.valid g) (hf : f.valid g) (ha : e.axis = f.axis)
    (hc : agree e.start f.start e.axis) : e = f := by
  rcases e with ⟨a,u,v⟩
  rcases f with ⟨b,w,z⟩
  cases a <;> cases b <;> simp [axis] at ha <;>
    simp [valid,edge,agree,start,axis] at he hf hc ⊢ <;> grind

lemma start_unique (he : e.valid g) (hf : f.valid g) (hc : e.start = f.start) : e = f := by
  rcases e with ⟨a,u,v⟩
  rcases f with ⟨b,w,z⟩
  cases a <;> cases b <;> simp [valid,edge,start] at he hf hc ⊢ <;> grind

lemma finish_unique (h : Regular g) (he : e.valid g) (hf : f.valid g)
    (hc : e.finish = f.finish) : e = f := by
  have := h.1.start
  rcases e with ⟨a,u,v⟩
  rcases f with ⟨b,w,z⟩
  cases a <;> cases b <;> simp [valid,edge,finish] at he hf hc ⊢ <;> grind

/-- Auxiliary. -/
def adjacent (e f : Leg k) := e.finish = f.start ∨ f.finish = e.start

lemma meet (h : Regular g) (he : e.valid g) (hf : f.valid g) {b c : Bool}
    (hc : e.key b = f.key c) : e = f ∨ e.adjacent f := by
  cases b <;> cases c
  · exact .inl (start_unique he hf hc)
  · exact .inr (.inr hc.symm)
  · exact .inr (.inl hc)
  · exact .inl (finish_unique h he hf hc)

lemma parity (he : e.valid g) (hf : f.valid g) (hc : e.finish = f.start) :
    (e.axis ≤ 1 ↔ ¬ f.axis ≤ 1) := by
  rcases e with ⟨a,u,v⟩
  rcases f with ⟨b,w,z⟩
  cases a <;> cases b <;> simp [axis] <;> simp [valid,edge,start,finish] at he hf hc <;> grind

lemma opposite (he : e.valid g) (hf : f.valid g) (hc : e.adjacent f) :
    (e.axis ≤ 1 ↔ ¬ f.axis ≤ 1) := by
  rcases hc with h | h
  · exact parity he hf h
  · have := parity hf he h; tauto

lemma fixed (E : Word k → ι → Bool) (e : Leg k) (i : Fin 4 × ι) (h : i.1 ≠ e.axis) :
    dir E e i = 0 := by
  rcases e with ⟨a,u,v⟩
  rcases i with ⟨j,r⟩
  cases a <;> fin_cases j <;> simp [axis] at h <;> simp [dir,embed,start,finish]

lemma constant (E : Word k → ι → Bool) (e : Leg k) (t : ℝ) (i : Fin 4 × ι)
    (h : i.1 ≠ e.axis) : point E e t i = embed E e.start i := by
  simp [point, fixed E e i h]

/-- Paper: `lem:separate`.

[Final Version, Separation, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
theorem orthogonal (he : e.valid g) (hf : f.valid g) (hc : e.adjacent f) :
    dot (dir E e) (dir E f) = 0 := by
  have ha : e.axis ≠ f.axis := by have := opposite he hf hc; grind
  unfold dot
  rw [PiLp.inner_apply]
  suffices (∑ i, inner ℝ (dir E e i) (dir E f i)) = 0 by rw [this,zero_div]
  apply sum_eq_zero
  intro i _
  by_cases hi : i.1 = e.axis
  · rw [fixed E f i (hi ▸ ha), inner_zero_right]
  · rw [fixed E e i hi, inner_zero_left]

end Leg
end
end Geo
end PcpForPpad
