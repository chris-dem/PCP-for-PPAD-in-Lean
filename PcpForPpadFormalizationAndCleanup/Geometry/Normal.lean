import PcpForPpadFormalizationAndCleanup.Geometry.Chord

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

lemma incoming (h : Regular g) (he : e.valid g) (E : Word k → ι → Bool) (a : ℝ) :
    e = entry g ∨ (∃ u, g.endpoint u ∧ point E e (lo a e) = endpoint g E a u) ∨
    ∃ f : Leg k, f.valid g ∧ f.finish = e.start := by
  rcases e with ⟨i,u,v⟩
  cases i <;> simp [valid] at he
  case enter => exact .inl (by simp [entry,he.1,he.2])
  case up => exact .inr (.inr ⟨(write,u,v),he,rfl⟩)
  case copy => exact .inr (.inr ⟨(up,u,v),he,rfl⟩)
  case down => exact .inr (.inr ⟨(copy,u,v),he,rfl⟩)
  case write =>
    right
    by_cases hu : u = g.source
    · exact .inr ⟨entry g,entry_valid g,by subst u; rfl⟩
    by_cases hp : g.prev u = none
    · exact .inl ⟨u,⟨he.1,hu,.inl hp⟩,by simp [endpoint,hp,he.2.2.1,lo]⟩
    obtain ⟨w,hw⟩ := prev_edge h he.1 hp
    exact .inr ⟨(down,w,u),hw,rfl⟩

lemma outgoing (h : Regular g) (he : e.valid g) (E : Word k → ι → Bool) (a : ℝ) :
    (∃ u, g.endpoint u ∧ point E e (1-a) = endpoint g E a u) ∨
    ∃ f : Leg k, f.valid g ∧ e.finish = f.start := by
  rcases e with ⟨i,u,v⟩
  cases i <;> simp [valid] at he
  case enter =>
    obtain ⟨w,hw⟩ := after_entry h
    exact .inr ⟨(write,g.source,w),hw,by rw [he.1]; rfl⟩
  case write => exact .inr ⟨(up,u,v),he,rfl⟩
  case up => exact .inr ⟨(copy,u,v),he,rfl⟩
  case copy => exact .inr ⟨(down,u,v),he,rfl⟩
  case down =>
    by_cases hn : g.next v = none
    · have hne : v ≠ g.source := by
        intro eq
        have hp := he.2.2.2.1
        rw [eq,h.1.start] at hp
        contradiction
      exact .inl ⟨v,⟨he.2.1,hne,.inr hn⟩,by simp [endpoint,he.2.2.2.1]⟩
    obtain ⟨w,hw⟩ := next_edge h he.2.1 hn
    exact .inr ⟨(write,v,w),hw,rfl⟩

lemma line_deriv (E : Word k → ι → Bool) (e : Leg k) (t : ℝ) :
    HasDerivAt (fun s => (line E e s).1) ((1:ℝ) • (line E e t).2) t :=
  ((hasDerivAt_id' t).smul_const (dir E e)).const_add (embed E e.start)

lemma arc_deriv (E : Word k → ι → Bool) (a : ℝ) (e f : Leg k) (t : ℝ) :
    HasDerivAt (fun s => (arc E a e f s).1) ((2*a) • (arc E a e f t).2) t := by
  have H := (((((hasDerivAt_id' t).const_sub 1).pow 2).const_mul a).smul_const
    (dir E e)).const_sub (embed E e.finish)
  have H' := H.add ((((hasDerivAt_id' t).pow 2).const_mul a).smul_const (dir E f))
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at H'
  rw [show (2*a) • (arc E a e f t).2 =
    -((a * (2 * (1-t) * -1)) • dir E e) + (a * (2*t)) • dir E f by simp only [arc]; module]
  exact H'

variable [Nonempty ι]

lemma variational {C : Set (Frame ι)} {b c r : ℝ} (hr : 0 < r)
    {F : ℝ → Frame ι} (hF : ∀ u ∈ Set.Icc b c, F u ∈ C)
    (ht : t ∈ Set.Icc b c) (hs : s ∈ Set.Icc b c)
    (hd : HasDerivAt (fun u => (F u).1) (r • (F t).2) t)
    (hn : nearest C x (F t)) : (s-t)*dot (F t).2 (x-(F t).1) ≤ 0 := by
  have hmin : IsMinOn (fun u => ‖x-(F u).1‖^2) (Set.Icc b c) t := by
    intro u hu
    have H := hn.2 _ (hF u hu)
    rw [norm_scale,norm_scale,div_le_div_iff_of_pos_right (by positivity)] at H
    exact pow_le_pow_left₀ (norm_nonneg _) H 2
  have H := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    (hd.const_sub x).norm_sq.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc b c).segment_subset ht hs))
  simp only [ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul,inner_neg_right,real_inner_smul_right] at H
  rw [dot_comm,dot, ← mul_div_assoc]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply nonpos_of_mul_nonpos_left _ hr
  linarith

lemma sides {C : Set (Frame ι)} {b c r : ℝ} (hr : 0 < r)
    {F : ℝ → Frame ι} (hF : ∀ u ∈ Set.Icc b c, F u ∈ C)
    (ht : t ∈ Set.Icc b c) (hd : HasDerivAt (fun u => (F u).1) (r • (F t).2) t)
    (hn : nearest C x (F t)) :
    (b < t → 0 ≤ dot (F t).2 (x-(F t).1)) ∧ (t < c → dot (F t).2 (x-(F t).1) ≤ 0) := by
  have hb := variational hr hF ht (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) hd hn
  have hc := variational hr hF ht (Set.right_mem_Icc.mpr (ht.1.trans ht.2)) hd hn
  constructor <;> intro H <;> nlinarith

/-- Auxiliary. -/
def top (g : PathData k) (E : Word k → ι → Bool) := point E (entry g) 0

/-- Paper: `lem:projection`.

[Final Version, Nearest points, p. 20](../../paper/PCP-for-PPAD-final.pdf#page=20) -/
theorem normal (h : Regular g) (ha : 0 < a) (ha' : a < 1/2)
    (hn : nearest (curve g E a) x p) (htop : p.1 ≠ top g E)
    (hend : ∀ u, g.endpoint u → p.1 ≠ endpoint g E a u) : dot p.2 (x-p.1) = 0 := by
  have ll (l : Leg k) : lo a l < 1-a := by unfold lo; split <;> linarith
  have L (l : Leg k) (hl : l.valid g) := fun {t} (ht : t ∈ Set.Icc (lo a l) (1-a)) =>
    sides (x := x) (F := line E l) one_pos (fun _ => line_mem hl) ht (line_deriv E l t)
  have A (l m : Leg k) (hl : l.valid g) (hm : m.valid g) (hc : l.finish = m.start) :=
    fun {t} (ht : t ∈ Set.Icc (0:ℝ) 1) =>
    sides (x := x) (F := arc E a l m) (by linarith : 0 < 2*a)
      (fun _ => arc_mem hl hm hc) ht (arc_deriv E a l m t)
  rcases curve_cases hn.1 with ⟨e,he,t,ht,rfl⟩ | ⟨e,f,he,hf,hc,t,ht,rfl⟩
  · apply le_antisymm
    · rcases ht.2.eq_or_lt with rfl | lt
      · rcases outgoing h he E a with ⟨u,hu,hu'⟩ | ⟨f,hf,hc⟩
        · exact (hend u hu hu').elim
        · have H := A e f he hf hc (Set.left_mem_Icc.mpr zero_le_one)
          rw [arc_zero] at H
          exact (H hn).2 zero_lt_one
      · exact (L e he ht hn).2 lt
    · rcases ht.1.eq_or_lt with eq | lt
      · subst t
        rcases incoming h he E a with rfl | ⟨u,hu,hu'⟩ | ⟨f,hf,hc⟩
        · exact (htop rfl).elim
        · exact (hend u hu hu').elim
        · have H := A f e hf he hc (Set.right_mem_Icc.mpr zero_le_one)
          rw [arc_one E a hc] at H
          simp only [lo,later hf he hc,ite_false] at hn ⊢
          exact (H hn).1 zero_lt_one
      · exact (L e he ht hn).1 lt
  · apply le_antisymm
    · rcases ht.2.eq_or_lt with rfl | lt
      · rw [arc_one E a hc] at hn ⊢
        exact (L f hf ⟨by simp [lo,later he hf hc],by linarith⟩ hn).2 (by linarith)
      · exact (A e f he hf hc ht hn).2 lt
    · rcases ht.1.eq_or_lt with eq | lt
      · subst t
        rw [arc_zero] at hn ⊢
        exact (L e he ⟨(ll e).le,le_rfl⟩ hn).1 (ll e)
      · exact (A e f he hf hc ht hn).1 lt

end
end Geo
end PcpForPpad
