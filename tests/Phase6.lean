import PcpForPpadFormalizationAndCleanup

open PcpForPpad PcpForPpad.Outer PcpForPpad.Outer.Program
namespace Phase6
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "F" => ZMod 5
lemma root : IsPrimitiveRoot (2:F) (2^2) := by
  simpa using (root_iff 5 (show 0 < (2:ℕ)^2 by decide) 2).mp (by decide)

-- The low bit comes first. Reversing the frequency order would exchange 1 and 2.
example : Program.val ![(1 : Fin 2),0] = 1 := by decide
example : revVal ![(1 : Fin 2),0] = 2 := by decide
example (f : ArrayK 2 F) : (Op.fft 2 2).run f = dft 2 f :=
  Op.fft_run _ _ root.pow_eq_one _
example (f : ArrayK 2 F) :
    (Op.inverse 2 2).run ((Op.fft 2 2).run f) = f := by
  rw [Op.fft_run _ _ root.pow_eq_one,Op.inverse_run root (by decide)]
example (f : ArrayK 2 F) : (Op.had 2).run ((Op.had 2).run f) = (4:F) • f := by
  rw [Op.had_run,Op.had_run,had_twice]
  norm_num
example (f : ArrayK 2 F) : (Op.shiftBy 2 2 5).run f = cyclic 5 f :=
  Op.shift_run root (by decide) _ _
example (f : ArrayK 2 F) (x : Address 2) : (Op.interval 2 0).run f x = 0 := by
  simp [Op.interval_run]
example (f : ArrayK 2 F) (x : Address 2) : (Op.interval 2 4).run f x = f x := by
  rw [Op.interval_run]
  exact ite_eq_left (digit x).isLt
example (f : ArrayK 2 F) (x : Address 2) :
    (interpolate 2 2 f).eval (2 ^ Program.val x) = f x :=
  interpolate_value root (by decide) _ _
example (x : Address 2) :
    (lagrange 2 (2:F) 3).eval (2^Program.val x) =
      if Program.val x = 3 then 1 else 0 :=
  lagrange_value root (by decide) (digit x).isLt (by decide)

-- A one-element group has no dilution of a selected address.
def trivialAction : Unit →* Equiv.Perm (Fin 2) := 1
example (D : ArrayK 2 F) (j : Address 2) (k : Gamma trivialAction) :
    let e := Equiv.refl (Fin 2)
    let ν := (Evolution.reorder e).symm j
    walsh F ν (coords trivialAction k).1 *
      pinpoint trivialAction F e (rankAt e ν) (Evolution.table trivialAction e D) k = D j :=
  Evolution.critical_read _ _ (by decide) _ _ _
example (f : Gamma trivialAction → F) :
    cutoff trivialAction F f Finset.univ = f :=
  cutoff_all _ _ _ (by decide) (by simp)

-- At the pivot both certificates remain available. No erasure precedes it.
example : Clock.tick 2 3 5 = ⟨2,2,3,false⟩ := by decide
example : Clock.tick 2 3 6 = ⟨2,2,3,true⟩ := by decide
example : Clock.locate 2 3 4 11 = (1,true,some ⟨2,0,0,false⟩,0) := by decide
example : Clock.locate 2 3 4 46 = (4,false,none,0) := by decide
example : Clock.Move 0 0 (Clock.tick 0 0 0) (Clock.tick 0 0 1) :=
  Clock.transitions _ _ _ (by decide)
example : Fintype.card (Port (Fin 4) (Fin 2)) = 34 := by rw [query_count]; simp

-- Parallel edges and nontrivial permutations both occur in the network recursion.
example (p : Equiv.Perm (Address 3)) : ∃ net : Network 3, net.run = p ∧ net.depth = 6 := by
  obtain ⟨net,h⟩ := Network.route p
  exact ⟨net,h,net.layers⟩
example : gate (fun a b => a && !b) (1:F) 0 = 1 := by
  exact gate_value _ true false
example (x : F) (h : x ≠ 0) (h' : x ≠ 1) : x*(x-1) ≠ 0 :=
  mul_ne_zero h (sub_ne_zero.mpr h')

-- A single wrong row among four gives a nonzero remainder.
def impulse : Unit → Unit → ArrayK 2 F := fun _ _ i => if Program.val i = 3 then 1 else 0
example : remainder (2:F) (fun _ : Unit => 1) (fun _ => Finset.univ) impulse ≠ 0 := by
  intro he
  have hc := (rows _ _ _ _ root (by decide)).mp he (digit.symm 3)
  simp [equation,impulse,Program.val] at hc

-- Repeated occurrences contribute twice. The child update uses the old grandchild.
open Evolution
example : Degree 2 (fun x : F => x*x) := by
  have h := occurrence_degree (d := 2) (fun _ : Bool => fun x : F => x)
    (fun _ => id) (fun _ _ _ => rfl) Finset.univ (by simp)
  simpa [sq] using h
example : Tower.update true
    (Tower.branch (2:F) (fun _ => Tower.branch 3 (fun _ => Tower.leaf 1))) =
    Tower.branch 0 (fun _ => Tower.branch 4 (fun _ => Tower.leaf 1)) := by
  simp [Tower.update,Tower.read,show (2:F)+3 = 0 by decide,show (3:F)+1 = 4 by decide]
example {k : ℕ} (g : PathData k) (h : PathLaws g) : PathLaws (extend 0 g) :=
  Evolution.paths 0 g h
example {k : ℕ} (g : PathData k) :
    ¬(extend 2 g).endpoint (extend 2 g).source := by simp [PathData.endpoint]
example : work 2 7 3 = 49 := by decide
example : width 2 3 2 = 25 := by decide

end Phase6
