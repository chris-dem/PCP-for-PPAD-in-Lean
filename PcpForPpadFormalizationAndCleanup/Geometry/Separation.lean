import PcpForPpadFormalizationAndCleanup.Geometry.Polygon

namespace PcpForPpad
namespace Geo
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι]
variable {k : ℕ} {g : PathData k} {E : Word k → ι → Bool} {d : ℝ}
open Kind
namespace Leg
variable {e f : Leg k}

lemma level (E : Word k → ι → Bool) (p : Key k) (i : Fin 4 × ι) :
    ∃ b, embed E p i = (if i.1 = 3 then 2 else 1) * bitR b := by
  rcases i with ⟨j,r⟩
  fin_cases j
  · exact ⟨E p.1 r, by simp [embed,bits]⟩
  · exact ⟨E p.2.1 r, by simp [embed,bits]⟩
  · exact ⟨p.2.2.1, by simp [embed]⟩
  · exact ⟨p.2.2.2, by simp [embed]⟩

lemma between (E : Word k → ι → Bool) (e : Leg k) (i : Fin 4 × ι) (t : ℝ) :
    point E e t i = mix t (embed E e.start i) (embed E e.finish i) := by
  simp [point,dir,mix]; ring

/-- Paper: `def:polygon`.

[Final Version, Encoded legs, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
theorem point_cube (E : Word k → ι → Bool) (e : Leg k) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    inCube (point E e t) := by
  intro i
  obtain ⟨a,ha⟩ := level E e.start i
  obtain ⟨b,hb⟩ := level E e.finish i
  rw [between,ha,hb]
  cases a <;> cases b <;> simp [mix,bitR] <;> split_ifs <;> constructor <;> linarith [ht.1,ht.2]

lemma snap_bit (a b c : Bool) {t : ℝ} (_ht : t ∈ Set.Icc (0:ℝ) 1) :
    |mix t (bitR a) (bitR b) - bitR (if 1/2 ≤ t then b else a)| ≤
    |mix t (bitR a) (bitR b) - bitR c| := by
  cases a <;> cases b <;> cases c <;> split_ifs <;>
    norm_num [mix,bitR] <;> grind [abs_eq_max_neg]

lemma snap (E : Word k → ι → Bool) (ha : e.axis ≠ f.axis)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    baseNorm (point E e t - embed E (e.key (decide (1/2 ≤ t)))) ≤
      baseNorm (point E e t - point E f s) := by
  apply norm_mono
  intro i
  simp only [PiLp.sub_apply]
  by_cases hi : i.1 = e.axis
  · rw [constant E f s i (hi ▸ ha),between]
    obtain ⟨a,ha⟩ := level E e.start i
    obtain ⟨b,hb⟩ := level E e.finish i
    obtain ⟨c,hc⟩ := level E f.start i
    let r : ℝ := if i.1 = 3 then 2 else 1
    have hh : embed E (e.key (decide (1/2 ≤ t))) i = r * bitR (if 1/2 ≤ t then b else a) := by
      by_cases h : 1/2 ≤ t <;> simp only [key,decide_eq_true_eq,h,ite_true,ite_false,ha,hb,r]
    rw [hh,ha,hb,hc, show mix t (r * bitR a) (r * bitR b) =
      r * mix t (bitR a) (bitR b) by unfold mix; ring, ← mul_sub, ← mul_sub, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (snap_bit a b c ht) (abs_nonneg _)
  · have hh := fixed E e i hi
    simp only [dir,PiLp.sub_apply,sub_eq_zero] at hh
    rw [constant E e t i hi]
    cases decide (1/2 ≤ t) <;> simp [key,hh]

variable [Nonempty ι]

lemma read_word (h : Separated g E d) {x y : Base ι} (hz : baseNorm (x-y) < d)
    {u v : Word k} (hu : g.valid u) (hv : g.valid v) (b : Fin 4)
    (hx : block x b = bits (E u)) (hy : block y b = bits (E v)) : u = v := by
  by_contra hn
  have hh := ms_le (x-y) b
  rw [show block (x-y) b = block x b - block y b from rfl, hx,hy,ms_bits] at hh
  exact (not_lt.mpr ((h.2.2 u v hu hv hn).trans hh)) (sq_lt_sq' (by linarith [h.1, nn (x-y)]) hz)

lemma read_flag {x y : Base ι} (hz : baseNorm (x-y) < 1)
    {a c : Bool} (b : Fin 4) (q : ℝ) (hq : 1 ≤ q)
    (hx : block x b = fun _ => q * bitR a) (hy : block y b = fun _ => q * bitR c) : a = c := by
  have hh := ms_le (x-y) b
  rw [show block (x-y) b = block x b - block y b from rfl, hx,hy] at hh
  cases a <;> cases c <;> simp [ms,bitR] at hh ⊢ <;> nlinarith [nn (x-y)]

lemma decode (h : Separated g E d) {p q : Key k}
    (hp : g.valid p.1 ∧ g.valid p.2.1) (hq : g.valid q.1 ∧ g.valid q.2.1)
    {x y : Base ι} (hz : baseNorm (x-y) < d) {P : Fin 4 → Prop}
    (hx : ∀ b, P b → block x b = block (embed E p) b)
    (hy : ∀ b, P b → block y b = block (embed E q) b) :
    (P 0 → p.1 = q.1) ∧ (P 1 → p.2.1 = q.2.1) ∧
    (P 2 → p.2.2.1 = q.2.2.1) ∧ (P 3 → p.2.2.2 = q.2.2.2) := by
  refine ⟨fun hb => read_word h hz hp.1 hq.1 0 (hx 0 hb) (hy 0 hb),
    fun hb => read_word h hz hp.2 hq.2 1 (hx 1 hb) (hy 1 hb), ?_, ?_⟩
  · intro hb
    apply read_flag (hz.trans_le h.2.1) 2 1 le_rfl <;> simp only [hx 2 hb,hy 2 hb,one_mul] <;> rfl
  · exact fun hb => read_flag (hz.trans_le h.2.1) 3 2 (by norm_num) (hx 3 hb) (hy 3 hb)

lemma key_eq (h : Regular g) (hs : Separated g E d)
    (he : e.valid g) (hf : f.valid g) {a b : Bool}
    (hz : baseNorm (embed E (e.key a) - embed E (f.key b)) < d) : e.key a = f.key b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := decode hs (vertices h he a) (vertices h hf b) hz
    (P := fun _ => True) (fun _ _ => rfl) (fun _ _ => rfl)
  exact Prod.ext (h₁ trivial) (Prod.ext (h₂ trivial) (Prod.ext (h₃ trivial) (h₄ trivial)))

/-- Paper: `lem:separate`.

[Final Version, Separation, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
theorem near (h : Regular g) (hs : Separated g E d) (he : e.valid g) (hf : f.valid g)
    {t s : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hs' : s ∈ Set.Icc (0:ℝ) 1)
    (hz : baseNorm (point E e t - point E f s) < d/3) : e = f ∨ e.adjacent f := by
  by_cases ha : e.axis = f.axis
  · left
    apply parallel he hf ha
    apply decode hs (vertices h he false) (vertices h hf false)
      (hz.trans (by linarith [hs.1] : d/3 < d)) (P := fun b => e.axis ≠ b)
    · exact fun b hb => funext fun j => constant E e t (b,j) (Ne.symm hb)
    · exact fun b hb => funext fun j => constant E f s (b,j) (by change b ≠ f.axis; grind)
  · apply meet h he hf (b := decide (1/2 ≤ t)) (c := decide (1/2 ≤ s))
    apply key_eq h hs he hf
    apply lt_of_le_of_lt (triangle _ (point E e t) _)
    rw [swap _ (point E e t)]
    apply lt_of_le_of_lt (add_le_add (snap E ha ht s) (triangle _ (point E f s) _))
    have hh := snap E (Ne.symm ha) hs' t
    rw [swap (point E f s) (point E e t)] at hh
    linarith

lemma different (he : e.valid g) : e.start ≠ e.finish := by
  rcases e with ⟨a,u,v⟩
  cases a <;> simp [valid,edge,start,finish] at he ⊢ <;> grind

omit [Nonempty ι] in
lemma coord (E : Word k → ι → Bool) (e : Leg k) (i : Fin 4 × ι) : |dir E e i| ≤ 2 := by
  obtain ⟨a,ha⟩ := level E e.start i
  obtain ⟨b,hb⟩ := level E e.finish i
  rw [dir,PiLp.sub_apply,ha,hb]
  cases a <;> cases b <;> split_ifs <;> norm_num [bitR]

/-- Paper: `lem:separate`.

[Final Version, Separation, p. 19](../../paper/PCP-for-PPAD-final.pdf#page=19) -/
theorem length_bounds (h : Regular g) (hs : Separated g E d) (he : e.valid g) :
    d ≤ baseNorm (dir E e) ∧ baseNorm (dir E e) ≤ 2 := by
  constructor
  · exact le_of_not_gt fun hz => different he (key_eq h hs he he (a := true) (b := false) hz).symm
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [only_block (fixed E e),ms]
    simpa using expect_le_expect (s := (univ : Finset ι)) (f := fun i => block (dir E e) e.axis i ^ 2)
      (g := fun _ => (2:ℝ)^2) (fun i _ => sq_le_sq.mpr ((coord E e (e.axis,i)).trans (le_abs_self _)))

end Leg
end
end Geo
end PcpForPpad
