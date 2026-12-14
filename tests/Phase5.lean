import PcpForPpadFormalizationAndCleanup

open PcpForPpad PcpForPpad.Outer
open scoped Matrix

namespace Phase5
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

-- The two binary blocks are independent even though the primes coincide.
def small : IndexGroup 10 := ⟨2,2,3,⟨by decide⟩,⟨by decide⟩,⟨by decide⟩,rfl⟩
example : (findBlocks 10).ret = some (2,2,3) := by decide
example : Nat.card (Factor 2) = 6 := (factor_count 2).trans (by decide)
example : Nat.card small.Bit = 10 := small.sizes.1
example : Nat.card (Gamma small.perm) ≤ 2^10 * 10^9 := small.order.2
example (x : Gamma small.perm) : (coords small.perm).symm (coords small.perm x) = x :=
  (coords small.perm).symm_apply_apply _
example (x : Gamma small.perm) : (standard small.perm).symm (standard small.perm x) = x :=
  (standard small.perm).symm_apply_apply _
example (x : Bits (Fin 2)) : walsh (ZMod 5) 0 x = 1 := by simp [walsh,dotBit]

-- In characteristic two the transposition has annihilator (X + 1)^2.
example : Seeds.width (Equiv.swap (0 : Fin 2) 1) ![1,0] 2 := by
  constructor
  · intro y
    refine ⟨y,?_⟩
    funext i
    fin_cases i <;> simp [Seeds.observations, Seeds.sample, Fin.sum_univ_two]
  · intro h
    have := Fintype.card_le_of_surjective _ h
    norm_num [Bits,ZMod.card] at this

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
example : findRoot 5 4 = some 2 := by decide
example : rankTest 1 (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = false := by
  rw [Bool.eq_false_iff,Ne,rank_iff]
  intro h
  have he : (0 : Fin 1 → ZMod 2) = 1 := h (by simp)
  exact zero_ne_one he
example : rankTest 1 (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = true := by
  rw [rank_iff]
  intro x y he
  simpa using he
example : ¬FullMinors (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
  intro h
  simpa using h (Function.Embedding.refl _)

def rep : LocalCode (Fin 3) (ZMod 2) := ⟨[![1,1,0],![0,1,1]]⟩
def received : Fin 3 → Bool → ZMod 2 := ![0,fun _ => 1,fun _ => 1]
example : rep.joint (U := Empty) 0 := by intro u; cases u
example : rep.usable 2 received (fun _ _ => 1) = true := by decide
example : rep.usable 1 received (fun _ _ => 1) = false := by decide
example : rep.decode (Equiv.refl _) 1 2 received 0 false = 1 := by
  have constant (x : Fin 3 → ZMod 2) (h : rep.valid x) : ∀ i, x i = x 1 := by
    have a := h ![1,1,0] (by simp [rep])
    have b := h ![0,1,1] (by simp [rep])
    simp [Fin.sum_univ_succ] at a b
    have hz : ∀ t : ZMod 2, -t = t := by decide
    intro i
    fin_cases i
    · exact (eq_neg_of_add_eq_zero_left a).trans (hz _)
    · rfl
    · exact (eq_neg_of_add_eq_zero_right b).trans (hz _)
  have hd : Separated rep.valid 1 := by
    intro x y hx hy hn
    have h : ∀ i, x i ≠ y i := by
      intro i e
      exact hn (funext fun j => by rw [constant x hx j,constant y hy j,
        ← constant x hx i, ← constant y hy i, e])
    simp [Walk.density,Walk.hit,h]
  have ok := (LocalCode.usable_iff rep 2 received (fun _ _ => 1)).mp (by decide)
  have hk : ⌈(1:ℝ)/2 * Fintype.card (Fin 3)⌉₊ = 2 := by norm_num
  have near : Walk.density {i | received i ≠ (fun _ : Bool => (1 : ZMod 2))} < 1/2 := by
    rw [← LocalCode.threshold_iff,hk,hammingDist_comm]
    exact ok.1
  have got := rep.decode_correct (Equiv.refl _) 1 hd received _ ok.2 near
  rw [hk] at got
  rw [got]
example : rep.decode (Equiv.refl _) 1 0 received 2 true = 0 := by decide
example : LocalCode.retained 3 1 = [[0,1,2]] := by decide
example : majority ![true,false] = false := by decide
example : majority ![false,true,true] = true := by decide
example : parse (none : Symbol (Fin 3) Bool Unit (ZMod 2)) = (0, fun _ => false) := rfl

noncomputable def repeated : Walk Bool Bool := fun _ => Equiv.swap false true
example (x : Bool) : reads repeated (true,true) x = reads repeated (false,false) x := by
  cases x <;> rfl
example : nextSet repeated 1 ∅ = ∅ := by
  ext i
  simp [nextSet, Walk.heavy, Walk.avg, Walk.hit]
example : Fintype.card (Fin 3 → Bool × Bool) = 64 := by simp
example (x : Bool) : reads repeated (true,false) x = reads repeated (true,true) x := rfl

#print axioms PcpForPpad.Outer.expansion
#print axioms PcpForPpad.Outer.tensor_agreement
#print axioms PcpForPpad.Outer.choose_checks
#print axioms PcpForPpad.Outer.OuterCode.orders
#print axioms PcpForPpad.Outer.Square.proximity
#print axioms PcpForPpad.Outer.recover
end Phase5
