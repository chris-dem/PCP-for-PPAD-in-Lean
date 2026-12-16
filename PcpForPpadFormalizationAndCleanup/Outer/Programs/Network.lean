import PcpForPpadFormalizationAndCleanup.Outer.Programs.Matching
import PcpForPpadFormalizationAndCleanup.Outer.Programs.Radix

namespace PcpForPpad.Outer.Program
variable {n : ℕ}

/-- Auxiliary. -/
def paired (n : ℕ) : Fin 2 × Address n ≃ Address (n+1) :=
  Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)

/-- Two switches per recursion level. Both halves run at the same clock.
Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
inductive Network : ℕ → Type where
  | empty : Network 0
  | level {n : ℕ} (a b : Address n → Fin 2) (middle : Fin 2 → Network n) : Network (n+1)

namespace Network

/-- Auxiliary. -/
def run : {n : ℕ} → Network n → Address n → Address n
  | _, empty, x => x
  | n+1, level a b q, x =>
    let y := switches a ((paired n).symm x)
    paired n (switches b (y.1, run (q y.1) y.2))

/-- Auxiliary. -/
def depth : {n : ℕ} → Network n → ℕ
  | _, empty => 0
  | _, level _ _ q => max (depth (q 0)) (depth (q 1)) + 2

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem layers (p : Network n) : p.depth = 2*n := by
  induction p with
  | empty => rfl
  | level a b q ih => simp [depth,ih,Nat.mul_succ]

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem route (p : Equiv.Perm (Address n)) : ∃ net : Network n, net.run = p := by
  induction n with
  | zero =>
    exact ⟨empty,funext fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    let e := paired n
    obtain ⟨a,b,q,hq⟩ := factor ((e.trans p).trans e.symm)
    choose t ht using fun i => ih (q i)
    refine ⟨level a b t,?_⟩
    funext x
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective x
    have hh := congrArg e (hq i j)
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply] at hh
    rw [hh]
    simp [run,e,switches,ht]

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem switch_test {K : Type} [Field K] (a : Address n → Fin 2) (b : Fin 2)
    (j : Address n) (x : ArrayK (n+1) K) (z : K) :
    z - x (joinBit b j) - (a j).val *
        (x (joinBit (b+1) j) - x (joinBit b j)) = 0 ↔
      z = x (paired n (switches a (b,j))) := by
  change _ ↔ z = x (joinBit (b+a j) j)
  have he : a j = 0 ∨ a j = 1 := by omega
  rcases he with h|h <;> simp [h,sub_eq_zero]

end Network
end PcpForPpad.Outer.Program
