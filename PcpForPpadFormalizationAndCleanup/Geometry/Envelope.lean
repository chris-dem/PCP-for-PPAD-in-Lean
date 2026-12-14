import PcpForPpadFormalizationAndCleanup.Geometry.Projection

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

/-- Auxiliary. -/
def up4 (ι : Type) [Fintype ι] : Base ι :=
  WithLp.toLp 2 fun i => if i.1 = 3 then 1 else 0

/-- Auxiliary. -/
def pole (g : PathData k) (E : Word k → ι → Bool) (z : ℝ) :=
  top g E - (2-z) • up4 ι

lemma top_cube (g : PathData k) (E : Word k → ι → Bool) : inCube (top g E) :=
  point_cube E (entry g) ⟨le_rfl,zero_le_one⟩

lemma dot_up (x : Base ι) : dot (up4 ι) x = height x := by
  rw [dot,PiLp.inner_apply,Fintype.sum_prod_type,height,Fintype.expect_eq_sum_div_card]
  simp [up4,block]

lemma entry_line (g : PathData k) (E : Word k → ι → Bool) (t : ℝ) :
    line E (entry g) t = (pole g E (2-2*t),(-2:ℝ) • up4 ι) := by
  have he : dir E (entry g) = (-2:ℝ) • up4 ι := by
    ext ⟨b,i⟩
    fin_cases b <;> norm_num [dir,entry,embed,start,finish,bitR,up4]
  simp only [line,pole,top,point,he,zero_smul,add_zero,Prod.mk.injEq,and_true]
  module

lemma low_embed (E : Word k → ι → Bool) (r : Key k) (hr : r.2.2.2 = false)
    (i : Fin 4 × ι) : embed E r i ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨b,hb⟩ := level E r i
  by_cases hi : i.1 = 3
  · rcases i with ⟨j,l⟩
    change j = 3 at hi
    subst j
    simp [embed,hr,bitR]
  · cases b <;> simp [hb,hi,bitR]

lemma horizontal (he : e.1 ≠ enter) (E : Word k → ι → Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∀ i, point E e t i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ j, point E e t (3,j) = 0) := by
  have hf : e.finish.2.2.2 = false := by rcases e with ⟨i,u,v⟩; cases i <;> rfl
  have hs : e.start.2.2.2 = false := by
    rcases e with ⟨i,u,v⟩
    cases i <;> first | rfl | exact (he rfl).elim
  constructor
  · intro i
    obtain ⟨hu,hu'⟩ := low_embed E e.start hs i
    obtain ⟨hv,hv'⟩ := low_embed E e.finish hf i
    rw [between,mix]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hu) (mul_nonneg ht.1 hv)
    · nlinarith [mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left hv' ht.1]
  · intro j; simp [point,dir,embed,hs,hf,bitR]

lemma is_entry (he : e.valid g) (hi : e.1 = enter) : e = entry g := by
  simp [valid,hi] at he
  exact Prod.ext hi (Prod.ext he.1 he.2)

lemma arc_coord (hc : e.finish = f.start) (he : e.valid g) (hf : f.valid g)
    (E : Word k → ι → Bool) (a t : ℝ) (i : Fin 4 × ι) :
    (arc E a e f t).1 i = point E e (1-a*(1-t)^2) i ∨
    (arc E a e f t).1 i = point E f (a*t^2) i := by
  by_cases h : i.1 = e.axis
  · have H : i.1 ≠ f.axis := by have := parity he hf hc; grind
    left
    simp [arc,point,fixed E f i H]
    simp [dir]; ring
  · right
    simp [arc,point,fixed E e i h,hc]

variable [Nonempty ι]

lemma pole_height (g : PathData k) (E : Word k → ι → Bool) (z : ℝ) :
    height (pole g E z) = z := by
  rw [pole,height_sub,top_height]
  simp [height,block,up4]

omit [Nonempty ι] in
lemma entry_box (g : PathData k) (E : Word k → ι → Bool) (z : ℝ) (i : Fin 4 × ι) :
    pole g E z i = if i.1 = 3 then z else embed E (entry g).finish i := by
  rcases i with ⟨b,j⟩
  fin_cases b <;> norm_num [pole,top,point,entry,embed,start,finish,bitR,up4]

lemma direction (h : Regular g) (hs : Separated g E d)
    (hp : p ∈ curve g E a) :
    d/2 ≤ baseNorm p.2 ∧ (∀ i, |p.2 i| ≤ 2) ∧ height p.2 ≤ 0 := by
  have hd (e : Leg k) : height (dir E e) ≤ 0 := by
    rcases e with ⟨i,u,v⟩
    cases i <;> norm_num [height,block,dir,embed,start,finish,bitR]
  rcases curve_cases hp with ⟨e,he,t,ht,rfl⟩ | ⟨e,f,he,hf,hc,t,ht,rfl⟩
  · exact ⟨by change d/2 ≤ baseNorm (dir E e); linarith [(length_bounds h hs he).1,hs.1],
      coord E e,hd e⟩
  have ht' := sub_nonneg.mpr ht.2
  have H := axes (length_bounds h hs he).1 (length_bounds h hs hf).1
    (orthogonal he hf (.inl hc)) (1-t) t
  rw [abs_of_nonneg ht',abs_of_nonneg ht.1] at H
  simp only [arc]
  refine ⟨by linarith,fun i => ?_,?_⟩
  · have hc' := combo_bound (coord E e) (coord E f) (1-t) t i
    rw [abs_of_nonneg ht',abs_of_nonneg ht.1] at hc'
    linarith
  · rw [← dot_up,dot_comm,dot_add,dot_scale,dot_scale,dot_comm _ (up4 ι),dot_up,
      dot_comm _ (up4 ι),dot_up]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht' (hd e))
      (mul_nonpos_of_nonneg_of_nonpos ht.1 (hd f))

lemma shape (H : Scales d a τ) (hp : p ∈ curve g E a) :
    ((∀ i, p.1 i ∈ Set.Icc (0:ℝ) 1) ∧ height p.1 ≤ 2*a) ∨
    (∃ z ∈ Set.Icc (2*a) 2, p = (pole g E z,(-2:ℝ) • up4 ι)) := by
  rcases curve_cases hp with ⟨e,he,t,ht,rfl⟩ | ⟨e,f,he,hf,hc,t,ht,rfl⟩
  · by_cases hi : e.1 = enter
    · rw [is_entry he hi,entry_line]
      exact .inr ⟨_,⟨by linarith [ht.2],by linarith [(cut_interval H.trim.le ht).1]⟩,rfl⟩
    obtain ⟨h₁,h₂⟩ := horizontal hi E (cut_interval H.trim.le ht)
    exact .inl ⟨h₁,by simp [line,height,block,h₂,H.trim.le]⟩
  left
  have small (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : a*s^2 ∈ Set.Icc (0:ℝ) a :=
    ⟨mul_nonneg H.trim.le (sq_nonneg _),by
      nlinarith [mul_le_mul_of_nonneg_left (show s^2 ≤ 1 by nlinarith [hs.1,hs.2]) H.trim.le]⟩
  obtain ⟨h₁,h₂⟩ := small (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  obtain ⟨h₃,h₄⟩ := small t ht
  have aux (i : Fin 4 × ι) : (arc E a e f t).1 i ∈ Set.Icc (0:ℝ) 1 ∧
      (i.1 = 3 → (arc E a e f t).1 i ≤ 2*a) := by
    have low (l : Leg k) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (hl : l.1 ≠ enter) :
        point E l u i ∈ Set.Icc (0:ℝ) 1 ∧ (i.1 = 3 → point E l u i ≤ 2*a) := by
      obtain ⟨h',h''⟩ := horizontal hl E hu
      refine ⟨h' i,fun eq => ?_⟩
      rcases i with ⟨b,j⟩
      change b = 3 at eq
      subst b
      rw [h'']; linarith [H.trim]
    rcases arc_coord hc he hf E a t i with h | h <;> rw [h]
    · by_cases hi : e.1 = enter
      · rw [is_entry he hi]
        change (line E (entry g) _).1 i ∈ _ ∧ (_ → (line E (entry g) _).1 i ≤ _)
        rw [entry_line,entry_box]
        split
        · exact ⟨⟨by linarith,by linarith [H.small.1]⟩,fun _ => by linarith⟩
        · exact ⟨low_embed E _ rfl i,by grind⟩
      · exact low e _ ⟨by linarith [H.allowed],by linarith⟩ hi
    · exact low f _ ⟨h₃,by linarith [H.allowed]⟩ (later he hf hc)
  refine ⟨fun i => (aux i).1,?_⟩
  simpa [height,block] using expect_le_expect (s := (univ : Finset ι))
    (f := fun i => (arc E a e f t).1 (3,i)) (g := fun _ => 2*a) (fun i _ => (aux (3,i)).2 rfl)

lemma cube_height (hx : inCube x) : height x ≤ 2 := by
  simpa [height,block] using expect_le_expect (s := (univ : Finset ι))
    (f := fun i => x (3,i)) (g := fun _ => (2:ℝ)) (fun i _ => (hx (3,i)).2)

lemma pole_mem (H : Scales d a τ) (hx : inCube x) (hh : 1/2 ≤ height x) :
    (pole g E (height x),(-2:ℝ) • up4 ι) ∈ curve g E a := by
  have K := line_mem (E := E) (entry_valid g) (a := a) (t := (2-height x)/2)
    ⟨by change 0 ≤ _; linarith [cube_height hx],by linarith [H.small.1]⟩
  rw [entry_line,show 2-2*((2-height x)/2) = height x by ring] at K
  exact K

/-- Paper: `lem:vertical`.

[Final Version, The source vertical, p. 20](../../paper/PCP-for-PPAD-final.pdf#page=20) -/
theorem vertical (H : Scales d a τ) (hn : nearest (curve g E a) x p)
    (hx : inCube x) (hh : 1/2 ≤ height x) (hr : baseNorm (x-p.1) ≤ 4*τ) :
    p = (pole g E (height x),(-2:ℝ) • up4 ι) := by
  rcases shape H hn.1 with h | ⟨z,hz,rfl⟩
  · have K := (abs_le.mp (height_le (x-p.1))).2
    rw [height_sub] at K
    linarith [h.2,H.small.1,H.small.2]
  · have hmin := hn.2 _ (pole_mem (g := g) (E := E) H hx hh)
    let w := x - pole g E (height x)
    have hw : dot (up4 ι) w = 0 := by rw [dot_up]; simp [w,height_sub,pole_height]
    have hu : baseNorm (up4 ι)^2 = 1 := by rw [← dot_self,dot_up]; simp [height,block,up4]
    change baseNorm (x - pole g E z) ≤ baseNorm w at hmin
    have H' := pow_le_pow_left₀ (nn _) hmin 2
    rw [show x - pole g E z = (height x - z) • up4 ι + w by unfold w pole; module,
      sq_add,dot_scale,hw,scale,mul_pow,hu,sq_abs] at H'
    rw [show z = height x by nlinarith [sq_nonneg (height x-z)]]

lemma perpendicular (h : Regular g) (H : Scales d a τ) (hn : nearest (curve g E a) x p)
    (hx : inCube x) (hr : baseNorm (x-p.1) ≤ 4*τ)
    (hf : FarFromEndpoints g.endpoint (endpoint g E a) τ x) : dot p.2 (x-p.1) = 0 := by
  rcases le_total (height x) (1/2) with hh | hh
  · exact tube_normal h H hn hh hr hf
  · rw [vertical H hn hx hh hr]
    simp only [dot_scale,dot_up,height_sub,pole_height,sub_self,mul_zero]

lemma curve_cube (H : Scales d a τ) (hp : p ∈ curve g E a) : inCube p.1 := by
  rcases shape H hp with h | ⟨z,hz,rfl⟩
  · exact fun i => ⟨by linarith [(h.1 i).1],by linarith [(h.1 i).2]⟩
  intro i
  simp only [entry_box]
  split
  · exact ⟨by linarith [hz.1,H.trim],hz.2⟩
  · obtain ⟨hu,hv⟩ := low_embed E (entry g).finish rfl i
    exact ⟨by linarith,by linarith⟩

lemma inner_box (H : Scales d a τ) (hn : nearest (curve g E a) x p)
    (hx : inCube x) (hh : height x ≤ 1) (hr : baseNorm (x-p.1) ≤ 4*τ) :
    ∀ i, p.1 i ∈ Set.Icc (0:ℝ) 1 := by
  rcases shape H hn.1 with h | ⟨z,hz,rfl⟩
  · exact h.1
  have h : z ≤ 1 := by
    rcases le_total (height x) (1/2) with hl | hl
    · have h' := (abs_le.mp (height_le (x - pole g E z))).1
      rw [height_sub,pole_height] at h'
      change baseNorm (x - pole g E z) ≤ 4*τ at hr
      linarith [H.small.1,H.small.2]
    · have eq := congrArg (fun p : Frame ι => height p.1) (vertical H hn hx hl hr)
      simp only [pole_height] at eq
      exact eq.trans_le hh
  intro i
  simp only [entry_box]
  split
  · exact ⟨by linarith [hz.1,H.trim],h⟩
  · exact low_embed E _ rfl i

end
end Geo
end PcpForPpad
