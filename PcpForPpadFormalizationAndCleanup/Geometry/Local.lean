import PcpForPpadFormalizationAndCleanup.Geometry.Curve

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

/-- Auxiliary. Use both legs as supports of a rounded corner. -/
def supports (g : PathData k) (E : Word k → ι → Bool) (a : ℝ) (p : Frame ι) (e : Leg k) :=
  e.valid g ∧ ∃ t ∈ Set.Icc (0:ℝ) 1, baseNorm (p.1 - point E e t) ≤ 4*a

/-- Auxiliary. -/
def window (E : Word k → ι → Bool) (a : ℝ) (e f : Leg k) (p : Frame ι) :=
  (∃ t ≤ 1-a, p = line E e t) ∨ (∃ t ≥ a, p = line E f t) ∨
    (∃ t ∈ Set.Icc (0:ℝ) 1, p = arc E a e f t)

lemma no_reverse (he : e.valid g) (hf : f.valid g) (hc : e.finish = f.start) :
    f.finish ≠ e.start := by
  rcases e with ⟨i,u,v⟩
  rcases f with ⟨j,w,z⟩
  cases i <;> cases j <;> simp [valid,edge,start,finish] at he hf hc ⊢ <;> grind

lemma later (he : e.valid g) (hf : f.valid g) (hc : e.finish = f.start) : f.1 ≠ enter := by
  rcases e with ⟨i,u,v⟩
  rcases f with ⟨j,w,z⟩
  cases j <;> simp
  cases i <;> simp [finish,start] at hc

lemma cut_interval (ha : 0 ≤ a) (ht : t ∈ Set.Icc (lo a e) (1-a)) : t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_trans (by unfold lo; split <;> simp [ha]) ht.1, by linarith [ht.2]⟩

lemma line_support (ha : 0 ≤ a) (he : e.valid g) (ht : t ∈ Set.Icc (lo a e) (1-a)) :
    supports g E a (line E e t) e := by
  refine ⟨he,t,cut_interval ha ht,?_⟩
  simp [line,norm_scale,ha]

variable [Nonempty ι]

lemma arc_support (h : Regular g) (hs : Separated g E d) (ha : 0 ≤ a)
    (he : e.valid g) (hf : f.valid g) (hc : e.finish = f.start) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    supports g E a (arc E a e f t) e ∧ supports g E a (arc E a e f t) f := by
  have H (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (v : Leg k) (hv : v.valid g) :
      baseNorm ((a*u^2) • dir E v) ≤ 2*a := by
    rw [scale,abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (length_bounds h hs hv).2 (show 0 ≤ a*u^2 by positivity),
      mul_le_mul_of_nonneg_left (show u^2 ≤ 1 by nlinarith [hu.1,hu.2]) ha]
  have hz : baseNorm ((arc E a e f t).1 - embed E e.finish) ≤ 4*a := by
    rw [show (arc E a e f t).1 - embed E e.finish =
      (a*t^2) • dir E f - (a*(1-t)^2) • dir E e by simp only [arc]; abel]
    apply (triangle _ 0 _).trans
    rw [swap 0,sub_zero,sub_zero]
    linarith [H t ht f hf,H (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ e he]
  exact ⟨⟨he,1,Set.right_mem_Icc.mpr zero_le_one,by simpa [point,dir] using hz⟩,
    ⟨hf,0,Set.left_mem_Icc.mpr zero_le_one,by simpa [point,hc] using hz⟩⟩

lemma within (h : Regular g) (hs : Separated g E d) (ha : 0 ≤ a)
    (hp : p ∈ curve g E a) (he : e.valid g) (hf : f.valid g) (hc : e.finish = f.start)
    (H : ∀ l, supports g E a p l → l = e ∨ l = f) : window E a e f p := by
  rcases curve_cases hp with ⟨l,hl,t,ht,rfl⟩ | ⟨l,m,hl,hm,hc',t,ht,rfl⟩
  · rcases H l (line_support ha hl ht) with rfl | rfl
    · exact .inl ⟨t,ht.2,rfl⟩
    · exact .inr (.inl ⟨t,by simpa [lo,later he hf hc] using ht.1,rfl⟩)
  · obtain ⟨hl',hm'⟩ := arc_support h hs ha hl hm hc' ht
    have := no_reverse he hf hc
    have := different he
    have := different hf
    rcases H l hl' with rfl | rfl <;> rcases H m hm' with rfl | rfl <;>
      first | exact .inr (.inr ⟨t,ht,rfl⟩) | grind

lemma singleton (h : Regular g) (hs : Separated g E d) (ha : 0 ≤ a)
    (hp : p ∈ curve g E a)
    (H : ∀ e f, supports g E a p e → supports g E a p f → e.finish ≠ f.start) :
    ∃ e t, supports g E a p e ∧ p = line E e t := by
  rcases curve_cases hp with ⟨l,hl,t,ht,rfl⟩ | ⟨l,m,hl,hm,hc,t,ht,rfl⟩
  · exact ⟨l,t,line_support ha hl ht,rfl⟩
  · obtain ⟨hl',hm'⟩ := arc_support h hs ha hl hm hc ht
    exact (H l m hl' hm' hc).elim

/-- Paper: `lem:local-chain`.

[Final Version, Local chains, p. 20](../../paper/PCP-for-PPAD-final.pdf#page=20) -/
theorem local_chain (h : Regular g) (hs : Separated g E d) (ha : 0 ≤ a)
    (hp : p ∈ curve g E a) (hq : q ∈ curve g E a)
    (hz : 8*a + baseNorm (p.1-q.1) < d/3) :
    (∃ e t s, e.valid g ∧ p = line E e t ∧ q = line E e s) ∨
    ∃ e f, e.valid g ∧ f.valid g ∧ e.finish = f.start ∧ window E a e f p ∧ window E a e f q := by
  let S := fun l => supports g E a p l ∨ supports g E a q l
  have validS (l) (hl : S l) : l.valid g := hl.elim And.left And.left
  have close (l m) (hl : S l) (hm : S m) : l = m ∨ l.adjacent m := by
    have aux (r w : Frame ι) (hr : supports g E a r l) (hw : supports g E a w m)
        (hrw : baseNorm (r.1-w.1) ≤ baseNorm (p.1-q.1)) : l = m ∨ l.adjacent m := by
      obtain ⟨hl,t,ht,ht'⟩ := hr
      obtain ⟨hm,s,hs',hs''⟩ := hw
      apply near h hs hl hm ht hs'
      rw [swap] at ht'
      linarith [triangle (point E l t) r.1 (point E m s), triangle r.1 w.1 (point E m s)]
    rcases hl with hl | hl <;> rcases hm with hm | hm
    · exact aux p p hl hm (by rw [sub_self]; simpa [norm_scale] using nn (p.1-q.1))
    · exact aux p q hl hm le_rfl
    · exact aux q p hl hm (swap _ _).le
    · exact aux q q hl hm (by rw [sub_self]; simpa [norm_scale] using nn (p.1-q.1))
  by_cases H : ∃ e f, S e ∧ S f ∧ e.finish = f.start
  · obtain ⟨e,f,he,hf,hc⟩ := H
    have all (l) (hl : S l) : l = e ∨ l = f := by
      rcases close l e hl he with eq | he'
      · exact .inl eq
      rcases close l f hl hf with eq | hf'
      · exact .inr eq
      have := opposite (validS l hl) (validS e he) he'
      have := opposite (validS l hl) (validS f hf) hf'
      have := parity (validS e he) (validS f hf) hc
      tauto
    exact .inr ⟨e,f,validS e he,validS f hf,hc,
      within h hs ha hp (validS e he) (validS f hf) hc (fun l hl => all l (.inl hl)),
      within h hs ha hq (validS e he) (validS f hf) hc (fun l hl => all l (.inr hl))⟩
  · obtain ⟨e,t,he,rfl⟩ := singleton h hs ha hp
      (fun l m hl hm hc => H ⟨l,m,.inl hl,.inl hm,hc⟩)
    obtain ⟨f,s,hf,rfl⟩ := singleton h hs ha hq
      (fun l m hl hm hc => H ⟨l,m,.inr hl,.inr hm,hc⟩)
    rcases close e f (.inl he) (.inr hf) with rfl | hc | hc
    · exact .inl ⟨e,t,s,he.1,rfl,rfl⟩
    · exact (H ⟨e,f,.inl he,.inr hf,hc⟩).elim
    · exact (H ⟨f,e,.inr hf,.inl he,hc⟩).elim

end
end Geo
end PcpForPpad
