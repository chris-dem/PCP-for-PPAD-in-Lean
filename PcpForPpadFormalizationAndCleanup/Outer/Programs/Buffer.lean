import PcpForPpadFormalizationAndCleanup.Outer.Programs.Stack

namespace PcpForPpad.Outer.Program.Stack
open Walk
variable {G D Q U : Type} [Zero U] {n : ℕ} (P : Walk G Q) (R : Rules G D U Q n)
  (x : Word G D U n)

/-- Auxiliary. -/
def initialized (t : ℕ) : Word G D U n :=
  fun k s d i => if i.val < t then x k s d i else 0

/-- Auxiliary. -/
def advance (i : Fin n) : Word G D U n :=
  fun k s d j => if i = j then R i k (view P (cut i.val x) k) s d else x k s d j

/-- Paper: `lem:scratch`.

[Final Version, Joint restoration, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem advance_prefix (h : faults P R x = ∅) (i : Fin n) :
    advance P R (initialized x i.val) i = initialized x (i.val+1) := by
  have he : cut i.val (initialized x i.val) = cut i.val x := by
    funext k s d j
    simp [initialized,cut,j.property]
  funext k s d j
  simp only [advance,he,initialized]
  split_ifs with h1 h2 h3 <;> try omega
  · subst j
    exact Eq.symm (not_ne_iff.mp fun hn => by
      have hf : k ∈ faults P R x := ⟨i,s,d,hn⟩
      simp [h] at hf)
  all_goals rfl

/-- Paper: `lem:scratch`.

[Final Version, Joint restoration, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem erase_prefix (i : Fin n) :
    initialized (initialized x (i.val+1)) i.val = initialized x i.val := by
  funext k s d j
  simp only [initialized]
  split_ifs <;> first | rfl | omega

/-- Paper: `lem:scratch`.

[Final Version, Joint restoration, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem boundaries : initialized x 0 = 0 ∧ initialized x n = x := by
  constructor <;> funext k s d j <;> simp [initialized]

/-- At every intermediate clock the uninitialized suffix is checked against zero.
Paper: `lem:scratch`.

[Final Version, Joint restoration, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
def active (t : ℕ) : Rules G D U Q n :=
  fun i k v s d => if i.val < t then R i k v s d else 0

/-- Paper: `lem:scratch`.

[Final Version, Joint restoration, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem prefix_rules (h : faults P R x = ∅) (t : ℕ) :
    faults P (active R t) (initialized x t) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro k ⟨i,s,d,hn⟩
  apply hn
  by_cases hi : i.val < t
  · have he : cut i.val (initialized x t) = cut i.val x := by
      funext l u e j
      simp [initialized,cut,lt_trans j.property hi]
    simp only [active,he,initialized,hi,ite_true]
    exact not_ne_iff.mp fun he => by
      have hf : k ∈ faults P R x := ⟨i,s,d,he⟩
      simp [h] at hf
  · simp [active,initialized,hi]

end PcpForPpad.Outer.Program.Stack
