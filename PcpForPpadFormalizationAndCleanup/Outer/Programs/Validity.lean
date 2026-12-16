import PcpForPpadFormalizationAndCleanup.Outer.Programs.Gates
import PcpForPpadFormalizationAndCleanup.Macrograph.Labels

namespace PcpForPpad.Outer.Program
open Macro Macro.Direction Macro.Phase
variable {n : ℕ} (I : EOLCircuitInstance n) (p : Phase) (k : ℕ) (b : Body)

/-- One row checks both stored bits and the comparison of the proposed bit.
Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
def passes :=
  ∀ j : Fin (height I), b (side p) (site I p j) = cell I p j (decide (j.val < k)) b ∧
    Macro.Flag I p j (decide (j.val < k)) b

lemma all_rows (hk : k ≤ height I) (hb : Bounded (height I) (b (side p))) :
    passes I p k b ↔ ∀ j : ℕ, b (side p) (site I p j) = cell I p j (decide (j < k)) b ∧
      Macro.Flag I p j (decide (j < k)) b := by
  refine ⟨fun h j => ?_,fun h j => h j⟩
  by_cases hj : j < height I
  · exact h ⟨j,hj⟩
  · have hs : height I ≤ site I p j := not_lt.mp ((perm_lt I (order p) j).not.mpr hj)
    simp [hb _ hs,cell,Macro.Flag,show ¬j < k by omega]

lemma computed_rows (hk : k ≤ height I) (hb : Bounded (height I) (b (side p)))
    (hp : computed p = true) :
    passes I p k b ↔ Conforms I (order p) (parameter I p (anchor p b)) k (b (side p)) := by
  rw [all_rows I p k b hk hb]
  let w := fun j => (b (side p) (site I p j)).1
  have he (j) : read I p j b = Macro.step I (order p) (parameter I p (anchor p b)) j w :=
    ite_eq_left hp
  constructor
  · intro h
    refine ⟨fun j => ?_,fun j hj => ?_,fun j hj => ?_⟩
    · have ht := congrArg Prod.snd (h j).1
      simpa [site,cell,apply_ite] using ht
    · have ht : w j = read I p j b := by
        simpa [cell,hj,w] using congrArg Prod.fst (h j).1
      refine ⟨ht.trans (he j),?_⟩
      change check I (order p) _ j (w j)
      rw [ht]
      exact (h j).2 (by simp [hj]) hp
    · simpa [cell,not_lt.mpr hj,site] using congrArg Prod.fst (h j).1
  · rintro ⟨ho,hv,hz⟩ j
    by_cases hj : j < k
    · have ht : w j = read I p j b := (hv j hj).1.trans (he j).symm
      refine ⟨Prod.ext ?_ ?_,fun _ _ => ?_⟩
      · simpa [cell,hj,w] using ht
      · simpa [cell,hj,site] using ho j
      · rw [← ht]; exact (hv j hj).2
    · refine ⟨Prod.ext ?_ ?_,by simp [Macro.Flag,hj]⟩
      · simpa [cell,hj,site] using hz j (le_of_not_gt hj)
      · simpa [cell,hj,site] using ho j

lemma copy_rows (hk : k ≤ height I) (hb : Bounded (height I) (b (side p)))
    (hp : computed p ≠ true) :
    passes I p k b ↔ b (side p) = Macro.take I forward k (fun j => (anchor p b j).1) := by
  have ho : order p = forward := by cases p <;> simp_all [computed,order]
  rw [all_rows I p k b hk hb,funext_iff]
  simp [site,ho,Macro.Flag,cell,Macro.read,hp,Macro.take,perm]

/-- Supply a forward template with its own start cells as external inputs.
The external table is static and each start occurs at just one terminal.
Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
def selfBody (A : Tape) : Body :=
  fun t => if t then A else fun j =>
    match (List.finRange n).find? (fun i => decide (terminal I.S i = j)) with
    | none => (false,false)
    | some i => A (start i)

lemma self_parameter (A : Tape) :
    parameter I fill (anchor fill (selfBody I A)) = input A := by
  funext i
  change (selfBody I A false (terminal I.S i)).1 = _
  have hx : (List.finRange n).find? (fun j => decide (terminal I.S j = terminal I.S i)) =
      some i := by
    cases he : (List.finRange n).find? (fun j => decide (terminal I.S j = terminal I.S i)) with
    | none => simpa using List.find?_eq_none.mp he i (by simp)
    | some j =>
      have ht := List.find?_some he
      simp only [decide_eq_true_eq] at ht
      rw [terminal_inj _ ht]
  simp [selfBody,hx,input]

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem passes_iff (hk : k ≤ height I) (hb : ∀ t, Bounded (height I) (b t)) :
    passes I fill (height I) (selfBody I (anchor p b)) ∧ passes I p k b ↔ At I p k b := by
  rw [← requirements_iff I p hk b,computed_rows I fill _ (selfBody I (anchor p b))
    le_rfl (hb (!side p)) rfl,self_parameter]
  unfold Requirements
  dsimp only
  apply and_congr_right
  intro _
  split
  · exact computed_rows I p k b hk (hb _) (by assumption)
  · exact copy_rows I p k b hk (hb _) (by assumption)

end PcpForPpad.Outer.Program
