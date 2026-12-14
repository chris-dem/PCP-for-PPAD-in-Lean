import PcpForPpadFormalizationAndCleanup.Geometry.Field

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
variable {p q : Frame ι} {x y : Base ι}

/-- The signed distance tests use a fixed list even on rejected branches.
Paper: `lem:coverage`.

[Final Version, Two-seed coverage, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
structure Reserve (k : ℕ) where
  word : Fin 7 → Word k
  out : Bool
  turn : Bool
  inc : Bool

/-- Auxiliary. -/
def visible (x : Base ι) (b : Fin 4) (v : ι → Bool) (τ : ℝ) :=
  ms (block x b - bits v) ≤ (5*τ)^2

/-- Auxiliary. -/
def Reserve.ok (R : Reserve k) (g : PathData k) (E : Word k → ι → Bool)
    (x : Base ι) (τ : ℝ) : Prop :=
  R.word 5 = g.source ∧ edge g (R.word 5) (R.word 6) ∧
  (R.out → edge g (R.word 0) (R.word 1)) ∧
  (R.inc → edge g (R.word 2) (R.word 3)) ∧
  (R.turn → R.out ∧ edge g (R.word 4) (R.word 0)) ∧
  (∀ u v, edge g u v → visible x 0 (E u) τ →
    R.out ∧ R.word 0 = u ∧ R.word 1 = v ∧
    ∀ w, edge g w u → R.turn ∧ R.word 4 = w) ∧
  (∀ u v, edge g u v → visible x 1 (E v) τ →
    R.inc ∧ R.word 2 = u ∧ R.word 3 = v)

/-- Auxiliary. -/
def active (o i j : Bool) : Fin 10 → Bool := ![o,o,o,i,i,i,i,j,true,true]

/-- Auxiliary. A line is represented by two copies of the same leg. -/
def slots (w : Fin 7 → Word k) : Fin 10 → Leg k × Leg k :=
  let A : Leg k := (write,w 0,w 1)
  let B : Leg k := (up,w 0,w 1)
  let C : Leg k := (up,w 2,w 3)
  let D : Leg k := (copy,w 2,w 3)
  let F : Leg k := (down,w 2,w 3)
  let V : Leg k := (enter,w 5,w 5)
  ![(A,A),(A,B),(B,B),(C,D),(D,D),(D,F),(F,F),((down,w 4,w 0),A),(V,V),(V,(write,w 5,w 6))]

/-- Auxiliary. -/
def piece (E : Word k → ι → Bool) (a : ℝ) (r : Leg k × Leg k) (s : ℝ) :=
  if r.1.1 = r.2.1 then line E r.1 (mix s (lo a r.1) (1-a)) else arc E a r.1 r.2 s

/-- Auxiliary. -/
def Reserve.draw (R : Reserve k) (E : Word k → ι → Bool) (a : ℝ) (i : Fin 10) :=
  piece E a (slots R.word i)

variable {R : Reserve k}

lemma slot_valid (hr : R.ok g E x τ) {i : Fin 10} (hi : active R.out R.inc R.turn i) :
    let r := slots R.word i
    r.1.valid g ∧ r.2.valid g ∧
    (if r.1.1 = r.2.1 then r.1 = r.2 else r.1.finish = r.2.start) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := hr
  fin_cases i <;> simp [active] at hi <;>
    simp [slots,valid,finish,start] <;> grind

lemma mix_mem {b c : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hb : b ≤ c) :
    mix t b c ∈ Set.Icc b c := by
  rw [show mix t b c = b + t*(c-b) by unfold mix; ring]
  exact convex_step ht ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩

lemma draw_mem (H : Scales d a τ) (hr : R.ok g E x τ) {i : Fin 10}
    (hi : active R.out R.inc R.turn i) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    R.draw E a i t ∈ curve g E a := by
  obtain ⟨he,hf,hc⟩ := slot_valid hr hi
  unfold Reserve.draw piece
  split <;> rename_i eq <;> simp only [eq,ite_true,ite_false] at hc
  · exact line_mem he (mix_mem ht (by unfold lo; split <;> linarith [H.allowed]))
  · exact arc_mem he hf hc ht

lemma mix_cover (H : Scales d a τ) (ht : t ∈ Set.Icc (lo a e) (1-a)) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, mix s (lo a e) (1-a) = t := by
  have hh : 0 < 1-a-lo a e := by unfold lo; split <;> linarith [H.allowed]
  refine ⟨(t-lo a e)/(1-a-lo a e),⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le,
    (div_le_one hh).mpr (by linarith [ht.2])⟩,?_⟩
  unfold mix
  field_simp
  ring

lemma see (hr : baseNorm (x-p.1) ≤ 4*τ) (b : Fin 4) (v : ι → Bool)
    (he : block p.1 b = bits v) : visible x b v τ := by
  unfold visible
  rw [← he,show block x b - block p.1 b = block (x-p.1) b from rfl]
  exact (ms_le _ _).trans (by nlinarith [nn (x-p.1)])

lemma consecutive (h : Regular g) (he : e.valid g) (hf : f.valid g)
    (hc : e.finish = f.start) :
    (∃ u v, edge g u v ∧
      ((e = (write,u,v) ∧ f = (up,u,v)) ∨
       (e = (up,u,v) ∧ f = (copy,u,v)) ∨
       (e = (copy,u,v) ∧ f = (down,u,v)))) ∨
    (∃ w u v, edge g w u ∧ edge g u v ∧ e = (down,w,u) ∧ f = (write,u,v)) ∨
    (∃ v, edge g g.source v ∧ e = entry g ∧ f = (write,g.source,v)) := by
  rcases e with ⟨i,u,v⟩
  cases i <;> simp [valid] at he
  case write =>
    have eq := start_unique hf (show valid g (up,u,v) from he) hc.symm
    exact .inl ⟨u,v,he,.inl ⟨rfl,eq⟩⟩
  case up =>
    have eq := start_unique hf (show valid g (copy,u,v) from he) hc.symm
    exact .inl ⟨u,v,he,.inr (.inl ⟨rfl,eq⟩)⟩
  case copy =>
    have eq := start_unique hf (show valid g (down,u,v) from he) hc.symm
    exact .inl ⟨u,v,he,.inr (.inr ⟨rfl,eq⟩)⟩
  case down =>
    rcases f with ⟨j,w,z⟩
    cases j <;> simp [valid,start,finish,edge] at hf hc
    · exact .inr (.inl ⟨u,v,z,he,by grind [edge],rfl,by grind⟩)
    grind
  case enter =>
    obtain ⟨w,hw⟩ := after_entry h
    have H' : (enter,u,v) = entry g := by simp [entry,he.1,he.2]
    rw [H'] at hc
    exact .inr (.inr ⟨w,hw,H',start_unique hf (show valid g (write,g.source,w) from hw) hc.symm⟩)

lemma covered (h : Regular g) (hr : R.ok g E x τ) (he : e.valid g) (hf : f.valid g)
    (hc : e = f ∨ e.finish = f.start)
    (hz : baseNorm (x-(piece E a (e,f) t).1) ≤ 4*τ) :
    ∃ i, active R.out R.inc R.turn i ∧ slots R.word i = (e,f) := by
  obtain ⟨h₁,h₂,_,_,_,out,inc⟩ := hr
  have O (u v) (hu : edge g u v) (hh : block (piece E a (e,f) t).1 0 = bits (E u)) :=
    out u v hu (see hz 0 (E u) hh)
  have I (u v) (hu : edge g u v) (hh : block (piece E a (e,f) t).1 1 = bits (E v)) :=
    inc u v hu (see hz 1 (E v) hh)
  have S (v) (hv : edge g g.source v) : R.word 6 = v := by
    rw [h₁] at h₂
    exact Option.some.inj (h₂.2.2.1.symm.trans hv.2.2.1)
  rcases hc with rfl | hc
  · rcases e with ⟨i,u,v⟩
    cases i <;> simp [valid] at he
    case write =>
      obtain ⟨ho,hu,hv,_⟩ := O u v he (by ext; simp [block,piece,line,point,dir,embed,start,finish,bits])
      exact ⟨0,ho,by simp [slots,hu,hv]⟩
    case up =>
      obtain ⟨ho,hu,hv,_⟩ := O u v he (by ext; simp [block,piece,line,point,dir,embed,start,finish,bits])
      exact ⟨2,ho,by simp [slots,hu,hv]⟩
    case copy =>
      obtain ⟨hi,hu,hv⟩ := I u v he (by ext; simp [block,piece,line,point,dir,embed,start,finish,bits])
      exact ⟨4,hi,by simp [slots,hu,hv]⟩
    case down =>
      obtain ⟨hi,hu,hv⟩ := I u v he (by ext; simp [block,piece,line,point,dir,embed,start,finish,bits])
      exact ⟨6,hi,by simp [slots,hu,hv]⟩
    case enter => exact ⟨8,rfl,by simp [slots,he.1,he.2,h₁]⟩
  · rcases consecutive h he hf hc with
      ⟨u,v,huv,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨w,u,v,hwu,huv,rfl,rfl⟩ | ⟨v,hv,rfl,rfl⟩
    · obtain ⟨ho,hu,hv,_⟩ := O u v huv (by ext; simp [block,piece,arc,dir,embed,start,finish,bits])
      exact ⟨1,ho,by simp [slots,hu,hv]⟩
    · obtain ⟨hi,hu,hv⟩ := I u v huv (by ext; simp [block,piece,arc,dir,embed,start,finish,bits])
      exact ⟨3,hi,by simp [slots,hu,hv]⟩
    · obtain ⟨hi,hu,hv⟩ := I u v huv (by ext; simp [block,piece,arc,dir,embed,start,finish,bits])
      exact ⟨5,hi,by simp [slots,hu,hv]⟩
    · obtain ⟨ho,hu,hv,hw⟩ := O u v huv (by ext; simp [block,piece,arc,dir,embed,start,finish,bits])
      exact ⟨7,(hw w hwu).1,by simp [slots,hu,hv,(hw w hwu).2]⟩
    · exact ⟨9,rfl,by simp [slots,entry,h₁,S v hv]⟩

/-- Paper: `lem:coverage`.

[Final Version, Two-seed coverage, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
theorem coverage (h : Regular g) (H : Scales d a τ) (hr : R.ok g E x τ)
    (hp : p ∈ curve g E a) (hz : baseNorm (x-p.1) ≤ 4*τ) :
    ∃ i, active R.out R.inc R.turn i ∧ ∃ t ∈ Set.Icc (0:ℝ) 1, p = R.draw E a i t := by
  suffices ∃ e f : Leg k, e.valid g ∧ f.valid g ∧ (e = f ∨ e.finish = f.start) ∧
      ∃ s ∈ Set.Icc (0:ℝ) 1, p = piece E a (e,f) s by
    obtain ⟨e,f,he,hf,hc,s,hs,rfl⟩ := this
    obtain ⟨i,hi,eq⟩ := covered h hr he hf hc hz
    exact ⟨i,hi,s,hs,by rw [Reserve.draw,eq]⟩
  rcases curve_cases hp with ⟨e,he,t,ht,rfl⟩ | ⟨e,f,he,hf,hc,t,ht,rfl⟩
  · obtain ⟨s,hs,heq⟩ := mix_cover H ht
    exact ⟨e,e,he,he,.inl rfl,s,hs,by simp [piece,heq]⟩
  · have hne : e.1 ≠ f.1 := by
      intro eq
      have hh : e.axis = f.axis := by unfold axis; rw [eq]
      have := parity he hf hc
      grind
    exact ⟨e,f,he,hf,.inr hc,t,ht,by simp [piece,hne]⟩

end
end Geo
end PcpForPpad
