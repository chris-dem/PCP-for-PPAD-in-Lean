import PcpForPpadFormalizationAndCleanup.Expanders.Mixing

namespace PcpForPpad.Outer.Repair
open Finset
noncomputable section
open scoped Classical

variable {V D U : Type}

/-- Auxiliary. -/
def flag (p : Prop) : ℕ := if p then 1 else 0

/-- Paper: `lem:outer-repair`.

[Final Version, Conflict repair, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
structure Checks (V D U : Type) where
  valid : V → U → Prop
  dst : Walk V D
  reverse : ∀ i, Function.Involutive (dst i)
  free : ∀ i v, dst i v ≠ v
  fails : D → V → U → U → Prop
  symmetric : ∀ i v a b, fails i v a b ↔ fails i (dst i v) b a

variable [Fintype V] [Fintype D]

/-- Auxiliary. -/
def edits (x y : V → U) := ∑ v, flag (x v ≠ y v)

omit [Fintype D] in
lemma triangle (x y z : V → U) : edits x z ≤ edits x y + edits y z := by
  unfold edits
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold flag
  split_ifs <;> grind

namespace Checks

variable (A : Checks V D U)

/-- Auxiliary. -/
def localCost (x : V → U) (v : V) (w : U) :=
  ∑ i, flag (A.fails i v w (x (A.dst i v)))

/-- Auxiliary. -/
def total (x : V → U) := ∑ v, A.localCost x v (x v)

/-- Auxiliary. -/
def Stable (x : V → U) := ∀ v w, A.valid v w → A.localCost x v (x v) ≤ A.localCost x v w

/-- Auxiliary. -/
def rejects (x : V → U) (v : V) := ¬A.valid v (x v) ∨ ∃ i, A.fails i v (x v) (x (A.dst i v))

/-- Auxiliary. -/
def bad (x : V → U) := ∑ v, flag (A.rejects x v)

lemma update (x : V → U) (v : V) (w : U) :
    A.total (Function.update x v w) + 2*A.localCost x v (x v) =
      A.total x + 2*A.localCost x v w := by
  let y := Function.update x v w
  unfold total localCost
  rw [sum_comm, sum_comm (f := fun z i => flag (A.fails i z (x z) (x (A.dst i z)))),
    Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let f := fun a : V → U => fun z => flag (A.fails i z (a z) (a (A.dst i z)))
  have splitSum (a : V → U) :
      ∑ z, f a z = 2 * f a v + ∑ z ∈ (univ.erase v).erase (A.dst i v), f a z := by
    have e : f a (A.dst i v) = f a v := by
      unfold f flag
      rw [A.reverse i v,← A.symmetric]
    rw [← add_sum_erase _ _ (mem_univ v),← add_sum_erase (univ.erase v) _
      (mem_erase.mpr ⟨A.free i v,mem_univ _⟩),e,two_mul,add_assoc]
  have equal : ∑ z ∈ (univ.erase v).erase (A.dst i v), f y z =
      ∑ z ∈ (univ.erase v).erase (A.dst i v), f x z := by
    apply sum_congr rfl
    intro z hz
    obtain ⟨h,h'⟩ := mem_erase.mp hz
    have hn : A.dst i z ≠ v := fun eq => h ((A.reverse i z).symm.trans (congrArg (A.dst i) eq))
    simp [f,y,Function.update_of_ne (mem_erase.mp h').1,Function.update_of_ne hn]
  have atV : f y v = flag (A.fails i v w (x (A.dst i v))) := by simp [f,y,A.free]
  change (∑ z, f y z) + 2*f x v = (∑ z, f x z) + 2*flag (A.fails i v w (x (A.dst i v)))
  rw [splitSum y,splitSum x,equal,atV]
  omega

/-- Minimize the conflict count among words still within the edit budget.
A strict local improvement saves two directed conflicts and costs one edit.
Paper: `lem:outer-repair`.

[Final Version, Conflict repair, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem stabilize (x : V → U) (hx : ∀ v, A.valid v (x v)) :
    ∃ y, (∀ v, A.valid v (y v)) ∧ A.Stable y ∧ edits x y + A.total y ≤ A.total x := by
  let P := fun n => ∃ y, (∀ v, A.valid v (y v)) ∧ edits x y + n ≤ A.total x ∧ A.total y = n
  have ex : ∃ n, P n := ⟨A.total x,x,hx,by simp [edits,flag],rfl⟩
  obtain ⟨y,hy,hb,he⟩ := Nat.find_spec ex
  refine ⟨y,hy,?_,by rwa [he]⟩
  intro v w hw
  by_contra! h
  let z := Function.update y v w
  have drop : A.total z < A.total y := by
    have ht := A.update y v w
    unfold z
    omega
  have few : edits y z ≤ 1 := by
    unfold edits
    rw [sum_eq_single v]
    · unfold flag; split <;> omega
    · intro u _ hn
      simp [z,hn,flag]
    · simp
  apply drop.not_ge
  rw [he]
  refine Nat.find_min' ex (m := A.total z) ⟨z,?_,by have := triangle x y z; omega,rfl⟩
  intro u
  by_cases hu : u = v
  · simpa [z,hu] using hw
  · simpa [z,hu] using hy u

/-- Paper: `lem:outer-repair`.

[Final Version, Conflict repair, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem repair (x : V → U) (zero : V → U) (h0 : ∀ v, A.valid v (zero v)) :
    ∃ y, (∀ v, A.valid v (y v)) ∧ A.Stable y ∧
      edits x y ≤ (1+2*Fintype.card D)*A.bad x ∧ A.total y ≤ 2*Fintype.card D*A.bad x := by
  let z := fun v => if A.valid v (x v) then x v else zero v
  have hz : ∀ v, A.valid v (z v) := by
    intro v
    unfold z
    split <;> simp_all
  have few : edits x z ≤ A.bad x := by
    apply sum_le_sum
    intro v _
    by_cases h : A.valid v (x v)
    · simp [z,h,flag]
    · simp [rejects,h,flag]
      split <;> omega
  have budget : A.total z ≤ 2*Fintype.card D*A.bad x := by
    let b := fun v => flag (A.rejects x v)
    have bound (i : D) (v : V) :
        flag (A.fails i v (z v) (z (A.dst i v))) ≤ b v + b (A.dst i v) := by
      by_cases hv : A.rejects x v
      · simp [b,flag,hv]; split <;> omega
      by_cases hw : A.rejects x (A.dst i v)
      · simp [b,flag,hw]; split <;> omega
      have hv' := not_or.mp hv
      have hw' := not_or.mp hw
      have hf : ¬A.fails i v (x v) (x (A.dst i v)) := fun h => hv'.2 ⟨i,h⟩
      simp [z,not_not.mp hv'.1,not_not.mp hw'.1,flag,hf]
    unfold total localCost
    rw [sum_comm]
    apply le_trans (sum_le_sum (fun i _ => sum_le_sum fun v _ => bound i v))
    simp_rw [sum_add_distrib,Equiv.sum_comp (A.dst _) b]
    simp [b,bad]; exact le_of_eq (by ring)
  obtain ⟨y,hy,stable,hb⟩ := A.stabilize z hz
  have ht := triangle x z y
  refine ⟨y,hy,stable,?_,by omega⟩
  rw [add_mul,one_mul]; omega

end Checks
end
end PcpForPpad.Outer.Repair
