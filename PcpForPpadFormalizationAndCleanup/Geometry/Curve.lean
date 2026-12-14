import PcpForPpadFormalizationAndCleanup.Geometry.Separation

namespace PcpForPpad
namespace Geo
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι]
variable {k : ℕ} {g : PathData k} {E : Word k → ι → Bool} {d : ℝ}
open Kind
open Leg
variable {a τ : ℝ} {e f l m : Leg k} {t s : ℝ}
/-- Auxiliary. -/
abbrev Frame (ι : Type) [Fintype ι] := Base ι × Base ι

variable {p q : Frame ι} {x y : Base ι}

/-- Auxiliary. -/
def entry (g : PathData k) : Leg k := (enter,g.source,g.source)

/-- Auxiliary. Only the top of the vertical is untrimmed. -/
def lo (a : ℝ) (e : Leg k) := if e.1 = enter then 0 else a

/-- Auxiliary. -/
def line (E : Word k → ι → Bool) (e : Leg k) (t : ℝ) : Frame ι :=
  (point E e t, dir E e)

/-- Quadratic Bézier arc and its velocity divided by twice the trim.
Paper: `def:curve`.

[Final Version, Rounded paths, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
def arc (E : Word k → ι → Bool) (a : ℝ) (e f : Leg k) (t : ℝ) : Frame ι :=
  (embed E e.finish - (a*(1-t)^2) • dir E e + (a*t^2) • dir E f,
   (1-t) • dir E e + t • dir E f)

/-- Auxiliary. -/
def onPiece (E : Word k → ι → Bool) (a : ℝ) (e f : Leg k) (p : Frame ι) :=
  (e = f ∧ ∃ t ∈ Set.Icc (lo a e) (1-a), p = line E e t) ∨
  (e.finish = f.start ∧ ∃ t ∈ Set.Icc (0:ℝ) 1, p = arc E a e f t)

/-- Paper: `def:curve`.

[Final Version, Rounded paths, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
def curve (g : PathData k) (E : Word k → ι → Bool) (a : ℝ) : Set (Frame ι) :=
  {p | ∃ e f, e.valid g ∧ f.valid g ∧ onPiece E a e f p}

/-- Paper: `def:curve`.

[Final Version, Rounded paths, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
def endpoint (g : PathData k) (E : Word k → ι → Bool) (a : ℝ) (u : Word k) : Base ι :=
  match g.prev u with
  | none => point E (write,u,(g.next u).getD u) a
  | some v => point E (down,v,u) (1-a)

/-- Paper: `def:curve`.

[Final Version, Rounded paths, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
theorem first (g : PathData k) (E : Word k → ι → Bool) (a : ℝ) (u : Word k) (j : ι) :
    endpoint g E a u (0,j) = bitR (E u j) := by
  unfold endpoint
  split <;> simp [point,dir,embed,start,finish,bits]

lemma arc_zero (E : Word k → ι → Bool) (a : ℝ) (e f : Leg k) :
    arc E a e f 0 = line E e (1-a) := by
  simp [arc,line,point,dir]
  module

lemma arc_one (E : Word k → ι → Bool) (a : ℝ) (hc : e.finish = f.start) :
    arc E a e f 1 = line E f a := by simp [arc,line,point,hc]

lemma line_mem (he : e.valid g) (ht : t ∈ Set.Icc (lo a e) (1-a)) :
    line E e t ∈ curve g E a := ⟨e,e,he,he,.inl ⟨rfl,t,ht,rfl⟩⟩

lemma arc_mem (he : e.valid g) (hf : f.valid g) (hc : e.finish = f.start)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : arc E a e f t ∈ curve g E a :=
  ⟨e,f,he,hf,.inr ⟨hc,t,ht,rfl⟩⟩

lemma curve_cases (hp : p ∈ curve g E a) :
    (∃ e, e.valid g ∧ ∃ t ∈ Set.Icc (lo a e) (1-a), p = line E e t) ∨
    (∃ e f, e.valid g ∧ f.valid g ∧ e.finish = f.start ∧
      ∃ t ∈ Set.Icc (0:ℝ) 1, p = arc E a e f t) := by
  obtain ⟨e,f,he,hf,⟨rfl,ht⟩|⟨hc,ht⟩⟩ := hp
  · exact .inl ⟨e,he,ht⟩
  · exact .inr ⟨e,f,he,hf,hc,ht⟩

lemma next_edge (h : Regular g) {u} (hu : g.valid u) (hn : g.next u ≠ none) :
    ∃ v, edge g u v := by
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hn
  exact ⟨v,edge_of_next h hu hv⟩

lemma prev_edge (h : Regular g) {u} (hu : g.valid u) (hn : g.prev u ≠ none) :
    ∃ v, edge g v u := by
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨hw,he⟩ := h.1.backward v u hu hv
  exact ⟨v,edge_of_next h hw he⟩

lemma entry_valid (g : PathData k) : (entry g).valid g := by simp [valid,entry]

lemma after_entry (h : Regular g) : ∃ v, edge g g.source v :=
  next_edge h h.1.source_valid (Option.isSome_iff_ne_none.mp h.1.outgoing)

/-- Paper: `def:curve`.

[Final Version, Rounded paths, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
theorem endpoint_mem (h : Regular g) (ha : a ≤ 1/2) {u : Word k} (hu : g.endpoint u) :
    ∃ T, (endpoint g E a u,T) ∈ curve g E a := by
  by_cases hn : g.prev u = none
  · obtain ⟨v,hv⟩ := next_edge h hu.1 ((h.2 u hu.1).2.resolve_left (by simp [hn]))
    simp only [endpoint,hn,hv.2.2.1,Option.getD_some]
    exact ⟨_,line_mem (e := (write,u,v)) (by simpa [valid] using hv) ⟨le_rfl,by linarith⟩⟩
  · obtain ⟨v,hv⟩ := prev_edge h hu.1 hn
    simp only [endpoint,hv.2.2.2.1]
    exact ⟨_,line_mem (e := (down,v,u)) (by simpa [valid] using hv)
      ⟨by change a ≤ 1-a; linarith,le_rfl⟩⟩

/-- Auxiliary. -/
def nearest (C : Set (Frame ι)) (x : Base ι) (p : Frame ι) :=
  p ∈ C ∧ ∀ q ∈ C, baseNorm (x-p.1) ≤ baseNorm (x-q.1)

lemma compact_curve (g : PathData k) (E : Word k → ι → Bool) (a : ℝ) :
    IsCompact (curve g E a) := by
  classical
  let L := {e : Leg k // e.valid g}
  let J := {r : Leg k × Leg k // r.1.valid g ∧ r.2.valid g ∧ r.1.finish = r.2.start}
  have eq : curve g E a =
      (⋃ e : L, line E e.val '' Set.Icc (lo a e.val) (1-a)) ∪
      (⋃ j : J, arc E a j.val.1 j.val.2 '' Set.Icc (0:ℝ) 1) := by
    ext p
    simp only [Set.mem_union,Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hp
      rcases curve_cases hp with ⟨e,he,t,ht,rfl⟩ | ⟨e,f,he,hf,hc,t,ht,rfl⟩
      · exact .inl ⟨⟨e,he⟩,t,ht,rfl⟩
      · exact .inr ⟨⟨(e,f),he,hf,hc⟩,t,ht,rfl⟩
    · rintro (⟨e,t,ht,rfl⟩ | ⟨j,t,ht,rfl⟩)
      · exact line_mem e.property ht
      · exact arc_mem j.property.1 j.property.2.1 j.property.2.2 ht
  rw [eq]
  exact (isCompact_iUnion fun e : L => isCompact_Icc.image (by unfold line point; fun_prop)).union
    (isCompact_iUnion fun j : J => isCompact_Icc.image (by unfold arc; fun_prop))

/-- Paper: `def:curve`.

[Final Version, Rounded paths, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
theorem project_exists (g : PathData k) (E : Word k → ι → Bool) (ha : a ≤ 1/2) (x : Base ι) :
    ∃ p, nearest (curve g E a) x p :=
  (compact_curve g E a).exists_isMinOn
    ⟨_,line_mem (entry_valid g) (t := 0) ⟨le_rfl,by linarith⟩⟩
    ((continuous_base.comp (continuous_const.sub continuous_fst)).continuousOn :
       ContinuousOn (fun p : Frame ι => baseNorm (x-p.1)) _)

end
end Geo
end PcpForPpad
