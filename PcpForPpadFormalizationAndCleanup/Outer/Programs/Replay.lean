import PcpForPpadFormalizationAndCleanup.Outer.Programs.Clock

namespace PcpForPpad.Outer.Program.Clock
open Walk Stack
variable {G D U Q Y : Type} [Zero U] [AddCommGroup Y] {n m : ℕ}

/-- Auxiliary. -/
abbrev Tape (G D U Y : Type) (n m : ℕ) :=
  Stack.Word G D U n × Stack.Word G D U n × Stack.Word G D U m × Y

variable (P : Walk G Q) (R S : Rules G D U Q n) (F : Rules G D U Q m)
  (x y : Stack.Word G D U n) (z : Stack.Word G D U m) (u v : Y)

/-- Auxiliary. -/
def resize (a b : ℕ) (w : Stack.Word G D U n) :=
  if h : a < b ∧ a < n then advance P R w ⟨a,h.2⟩ else initialized w b

lemma resize_eq (hx : faults P R x = ∅) {a b : ℕ} (_hb : b ≤ n) (h : b ≤ a+1) :
    resize P R a b (initialized x a) = initialized x b := by
  unfold resize
  split
  · rename_i ht
    have he := advance_prefix P R x hx ⟨a,ht.2⟩
    exact he.trans (by dsimp; rw [show a+1 = b by omega])
  · funext k s d i
    simp only [initialized]
    split_ifs <;> first | rfl | omega

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
def snapshot (a : State) : Tape G D U Y n m :=
  (initialized x a.old,initialized y a.new,initialized z a.focus,if a.after then v else u)

variable (readDelta : Stack.Word G D U m → Y)

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
def replay (a b : State) (w : Tape G D U Y n m) : Tape G D U Y n m :=
  (resize P R a.old b.old w.1,resize P S a.new b.new w.2.1,
    resize P F a.focus b.focus w.2.2.1,
    if a.after = b.after then w.2.2.2
    else if b.after then w.2.2.2 + readDelta w.2.2.1 else w.2.2.2 - readDelta w.2.2.1)

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem replay_move (hx : faults P R x = ∅) (hy : faults P S y = ∅)
    (hz : faults P F z = ∅) (hd : u + readDelta z = v)
    {a b : State} (h : Move n m a b) :
    replay P R S F readDelta a b (snapshot x y z u v a) = snapshot x y z u v b ∧
    replay P R S F readDelta b a (snapshot x y z u v b) = snapshot x y z u v a := by
  have hv : v - readDelta z = u := by rw [← hd,add_sub_cancel_right]
  cases h <;> simp only [snapshot,replay,Prod.mk.injEq] <;> refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals first
    | exact resize_eq P R x hx (by omega) (by omega)
    | exact resize_eq P S y hy (by omega) (by omega)
    | exact resize_eq P F z hz (by omega) (by omega)
    | simp [(boundaries z).2,hd,hv]

omit [AddCommGroup Y] in
/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem handoff (w : Y) :
    snapshot x y z u v (tick n m (period n m)) =
      (0,y,0,v) ∧
    snapshot y x z v w (tick n m 0) = (y,0,0,v) := by
  simp [snapshot,(ends n m).1,(ends n m).2,(boundaries x).1,(boundaries y).2,
    (boundaries z).1]

variable {H I X K : Type} [Group H] [Fintype I] [DecidableEq I] [Fintype H]
  [Field K] [AddCommGroup X] [Module K X] [Module K Y]
  {r : ℕ} (ρ : H →* Equiv.Perm I) (e : Fin r ≃ I) (f : Gamma ρ → X)
  (E : (Gamma ρ → X) →ₗ[K] (Gamma ρ → Y))

/-- The focus reader only sees the completed focus buffer at the pivot.
Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem orbit_tick (hx : faults P R x = ∅) (hy : faults P S y = ∅)
    (hz : faults P F z = ∅) (h : (2:K) ≠ 0) (j : Fin (2^r)) (k : Gamma ρ)
    (readFocus : Stack.Word G D U m → H → H → X)
    (hr : readFocus z = gather ρ K e f ((number e).symm j) k)
    (t : ℕ) (ht : t < period n m) :
    let read := fun w => pivotMap ρ K E ((number e).symm j) k (readFocus w)
    let atTime := fun i => snapshot x y z (target ρ K e f E j.val k)
      (target ρ K e f E (j.val+1) k) (tick n m i)
    replay P R S F read (tick n m t) (tick n m (t+1)) (atTime t) = atTime (t+1) ∧
    replay P R S F read (tick n m (t+1)) (tick n m t) (atTime (t+1)) = atTime t := by
  intro read atTime
  apply replay_move P R S F x y z _ _ read hx hy hz _ (transitions n m t ht)
  unfold read
  rw [hr]
  exact (reversible ρ K e f E h j k).1

end PcpForPpad.Outer.Program.Clock
