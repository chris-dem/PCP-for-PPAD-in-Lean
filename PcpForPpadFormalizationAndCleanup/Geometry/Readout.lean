import PcpForPpadFormalizationAndCleanup.Geometry.Stability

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

/-- Auxiliary. All algebra on one word position uses the same piece formulas. -/
def oneBit (b : Bool) : Word 1 := fun _ => b

/-- Auxiliary. -/
def singleCode (w : Word 1) (_ : Unit) := w 0

/-- Auxiliary. -/
def localFrame (a : ℝ) (bits : Fin 7 → Bool) {n : ℕ} (j : Index n) :=
  piece singleCode a (slots (oneBit ∘ bits) j.1) (grid j.2)

/-- Auxiliary. -/
def restrictLeg (E : Word k → ι → Bool) (i : ι) (e : Leg k) : Leg 1 :=
  (e.1,oneBit (E e.2.1 i),oneBit (E e.2.2 i))

omit [Fintype ι] in
lemma restrictSlots (E : Word k → ι → Bool) (i : ι) (w : Fin 7 → Word k) (j : Fin 10) :
    slots (oneBit ∘ fun r => E (w r) i) j =
      (restrictLeg E i (slots w j).1,restrictLeg E i (slots w j).2) := by
  fin_cases j <;> rfl

lemma restrict_coords (E : Word k → ι → Bool) (i : ι) (e : Leg k) (b : Fin 4) :
    embed singleCode (restrictLeg E i e).start (b,()) = embed E e.start (b,i) ∧
    embed singleCode (restrictLeg E i e).finish (b,()) = embed E e.finish (b,i) := by
  rcases e with ⟨j,u,v⟩
  cases j <;> exact ⟨rfl,rfl⟩

lemma restrict_piece (E : Word k → ι → Bool) (a t : ℝ) (i : ι) (e f : Leg k) (b : Fin 4) :
    let q := piece singleCode a (restrictLeg E i e,restrictLeg E i f) t
    let p := piece E a (e,f) t
    q.1 (b,()) = p.1 (b,i) ∧ q.2 (b,()) = p.2 (b,i) := by
  have he := restrict_coords E i e b
  have hf := restrict_coords E i f b
  have hl : lo a (restrictLeg E i e) = lo a e := rfl
  by_cases h : e.1 = f.1
  · have hh : (restrictLeg E i e).1 = (restrictLeg E i f).1 := h
    simp [piece,h,hh,line,point,hl,dir,he]
  · have hh : (restrictLeg E i e).1 ≠ (restrictLeg E i f).1 := h
    simp [piece,h,hh,arc,dir,he,hf]

/-- Auxiliary. A failed validation or a missing edge need not supply its words. -/
def needed (o inc turn : Bool) : Fin 7 → Bool := ![o,o,inc,inc,turn,true,true]

variable {R : Reserve k} {n L m : ℕ}

omit [Fintype ι] in
lemma roles_match (i : ι) (B : Fin 7 → Bool)
    (hB : ∀ r, needed R.out R.inc R.turn r → B r = E (R.word r) i)
    (ht : R.turn → R.out) (j : Fin 10) (hj : active R.out R.inc R.turn j) :
    slots (oneBit ∘ B) j = slots (oneBit ∘ fun r => E (R.word r) i) j := by
  have h₀ : R.out → B 0 = E (R.word 0) i := hB 0
  have h₁ : R.out → B 1 = E (R.word 1) i := hB 1
  have h₂ : R.inc → B 2 = E (R.word 2) i := hB 2
  have h₃ : R.inc → B 3 = E (R.word 3) i := hB 3
  have h₄ : R.turn → B 4 = E (R.word 4) i := hB 4
  have h₅ := hB 5 rfl
  have h₆ := hB 6 rfl
  fin_cases j <;> simp [active] at hj <;> simp [slots,h₅,h₆] <;> grind

lemma local_eq (i : ι) (b : Fin 4) (B : Fin 7 → Bool)
    (hB : ∀ r, needed R.out R.inc R.turn r → B r = E (R.word r) i)
    (ht : R.turn → R.out) (j : Index n) (hj : active R.out R.inc R.turn j.1) :
    (localFrame a B j).1 (b,()) = (R.atGrid E a j).1 (b,i) ∧
    (localFrame a B j).2 (b,()) = (R.atGrid E a j).2 (b,i) := by
  rw [localFrame,roles_match i B hB ht _ hj,restrictSlots]
  exact restrict_piece E a _ i _ _ b

/-- A finite input row contains exactly four scalar codes and seven logical bits.
Paper: `lem:readout`.

[Final Version, Local evaluation, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
structure Row (L : ℕ) where
  code : Fin 4 → Fin (L+1)
  bits : Fin 7 → Bool

/-- Auxiliary. -/
def Row.value (r : Row L) (b : Fin 4) := 3 * grid (r.code b) - 1

/-- Auxiliary. -/
def Row.public (r : Row L) (b : Fin 4) :=
  ![bitR (r.bits 5),bitR (r.bits 5),0,2] b

lemma public_eq {r : Row L} {i : ι} (h : r.bits 5 = E g.source i) (b : Fin 4) :
    r.public b = top g E (b,i) := by
  fin_cases b <;> simp [Row.public,top,point,entry,embed,start,bits,h,bitR] <;> rfl

/-- Auxiliary. -/
def Row.cost (r : Row L) (a : ℝ) (j : Index n) :=
  ∑ b : Fin 4, (r.value b - (localFrame a r.bits j).1 (b,()))^2

/-- Auxiliary. -/
def cost (x : Base ι) (p : Frame ι) (i : ι) :=
  ∑ b : Fin 4, (x (b,i) - p.1 (b,i))^2

lemma mean_cost (x : Base ι) (p : Frame ι) : (𝔼 i, cost x p i) = score x p := by
  rw [score,sum_blocks]
  simp [cost,ms,block,expect_sum_comm]

/-- Auxiliary. -/
def Row.correct (r : Row L) (x : Base ι) (R : Reserve k) (E : Word k → ι → Bool)
    (i : ι) (η : ℝ) :=
  (∀ b, |r.value b - x (b,i)| ≤ η/100) ∧
  (∀ l, needed R.out R.inc R.turn l → r.bits l = E (R.word l) i)

variable [Nonempty ι] {η : ℝ}

/-- Paper: `lem:readout`.

[Final Version, Local evaluation, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem cost_error (H : Scales d a τ) (hx : inCube x) (hR : R.ok g E x τ)
    (hL : 0 < L) (hn : 0 < n) {i : ι} {r : Row L} (hc : r.correct x R E i η)
    {j : Index n} (hj : active R.out R.inc R.turn j.1) :
    |r.cost a j - cost x (R.atGrid E a j) i| ≤ η/2 := by
  have ht := fun h => (hR.2.2.2.2.1 h).1
  have hp := curve_cube H (draw_mem H hR hj (grid_mem hn j.2))
  let p := R.atGrid E a j
  have h (b) : |(r.value b - (localFrame a r.bits j).1 (b,()))^2 -
      (x (b,i)-p.1 (b,i))^2| ≤ η/8 := by
    have hu := grid_mem hL (r.code b)
    have hv : r.value b ∈ Set.Icc (-1:ℝ) 2 := by
      unfold Row.value; constructor <;> linarith [hu.1,hu.2]
    have hw : p.1 (b,i) ∈ Set.Icc (-1:ℝ) 2 := hp (b,i)
    have hz : |(r.value b - p.1 (b,i))+(x (b,i)-p.1 (b,i))| ≤ 6 := by
      rw [abs_le]
      constructor <;> linarith [hv.1,hv.2,hw.1,hw.2,(hx (b,i)).1,(hx (b,i)).2]
    rw [(local_eq (a := a) i b _ hc.2 ht j hj).1,sq_sub_sq,sub_sub_sub_cancel_right,abs_mul,mul_comm]
    have he := (abs_nonneg _).trans (hc.1 b)
    apply (mul_le_mul (hc.1 b) hz (abs_nonneg _) he).trans
    linarith
  unfold Row.cost cost
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun b _ => h b)).trans
  simp; linarith

end
end Geo
end PcpForPpad
