import PcpForPpadFormalizationAndCleanup.Outer.Codes.Seeds
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Expansion

namespace PcpForPpad.Outer.Seeds
open Finset
open scoped BigOperators
open Cslib.Algorithms.Lean

variable {I H : Type} [Fintype I] [DecidableEq I] [Group H] [Fintype H]
  (ρ : H →* Equiv.Perm I)

/-- Auxiliary. -/
def total (x : Batch I) (y : Bits I) : ℤ :=
  ∑ g, ∑ i, walsh ℤ y (shift ρ g (x i))

/-- Auxiliary. -/
def verify (x : Batch I) : Bool :=
  decide (∀ y : Bits I, y ≠ 0 → |total ρ x y| ≤ (Fintype.card H : ℤ) * 48)

/-- Paper: `lem:outer-seeds`.

[Final Version, Translation windows, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem verify_iff (x : Batch I) : verify ρ x ↔ ∀ y : Bits I, y ≠ 0 →
    |𝔼 g, 𝔼 i, walsh ℝ y (shift ρ g (x i))| ≤ 1/2 := by
  rw [verify,decide_eq_true_eq]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  have eq : (𝔼 g, 𝔼 i, walsh ℝ y (shift ρ g (x i))) =
      (total ρ x y : ℝ) / 96 / Fintype.card H := by
    simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Nat.cast_ofNat,← sum_div,
      total,walsh,Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [eq,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 96),
    abs_of_pos (by positivity : 0 < (Fintype.card H : ℝ)),
    div_le_iff₀ (by positivity),div_le_iff₀ (by norm_num)]
  rw [show (1:ℝ)/2 * Fintype.card H * 96 = Fintype.card H * 48 by ring]
  norm_cast

/-- Auxiliary. -/
def work (u n : ℕ) := 96*u*(2^n)*(n+1)^2

/-- Auxiliary. -/
def check (x : Batch I) : TimeM ℕ Bool := ⟨verify ρ x,work (Fintype.card H) (Fintype.card I)⟩

/-- Paper: `lem:outer-seeds`.

[Final Version, Translation windows, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem seed_search [Nonempty I] (r : H) (hr : Transitive (ρ r))
    {m : ℕ} (order : Fin m ≃ Batch I) :
    let n := Fintype.card I
    let s := Charged.search (check ρ) (List.ofFn order)
    m = 2^(n*96) ∧ s.time ≤ 2^(n*96) * (work (Fintype.card H) n+1) ∧
    ∃ x, s.ret = some x ∧ ∀ y : Bits I, y ≠ 0 →
      |𝔼 g, 𝔼 i, walsh ℝ y (shift ρ g (x i))| ≤ 1/2 := by
  have hm : m = 2^(Fintype.card I*96) := by
    simpa [Batch,Bits,ZMod.card,pow_mul] using Fintype.card_congr order
  obtain ⟨ht,hn,hs⟩ := Charged.search_spec (test := check ρ) (List.ofFn order)
    (B := work (Fintype.card H) (Fintype.card I)) (fun _ _ => le_rfl)
  rw [List.length_ofFn] at ht
  refine ⟨hm,ht.trans_eq (by rw [hm]),?_⟩
  cases e : (Charged.search (check ρ) (List.ofFn order)).ret with
  | none =>
    obtain ⟨x,hx⟩ := bias ρ r hr
    exact False.elim (hn.mp e x (List.mem_ofFn.mpr (order.surjective x))
      ((verify_iff ρ x).mpr hx))
  | some x => exact ⟨x,rfl,(verify_iff _ _).mp (hs x e).2⟩

end PcpForPpad.Outer.Seeds
