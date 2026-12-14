import PcpForPpadFormalizationAndCleanup.Outer.Codes.Recurrence

namespace PcpForPpad.Outer.Seeds
open Finset
open scoped BigOperators
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

lemma uniform_image [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Surjective f) (g : B → ℝ) :
    (𝔼 x, g (f x)) = 𝔼 y, g y := by
  have shift (y : B) : (𝔼 x, g (f x + y)) = 𝔼 x, g (f x) := by
    obtain ⟨z,rfl⟩ := hf y
    exact Fintype.expect_equiv (Equiv.addRight z) _ _ (by intro x; simp)
  calc
    _ = 𝔼 y, 𝔼 x, g (f x + y) := by simp_rw [shift]; simp
    _ = 𝔼 x, 𝔼 y, g (f x + y) := expect_comm ..
    _ = 𝔼 _ : A, 𝔼 y, g y := expect_congr rfl fun x _ =>
      Fintype.expect_equiv (Equiv.addLeft (f x)) _ _ (fun _ => rfl)
    _ = _ := Fintype.expect_const _

/-- Auxiliary. -/
def hits (b x : ZMod 2) : ℝ := if x = b then 1 else 0

/-- Auxiliary. -/
def factor (b x : ZMod 2) : ℝ := if x = b then 1/2 else 1

/-- Auxiliary. -/
def score (k : ℕ) (b : ZMod 2) (z : Bits B) := (2:ℝ)^(24*k) * ∏ i, factor b (z i)

lemma score_pos (k : ℕ) (b : ZMod 2) (z : Bits B) : 0 ≤ score k b z := by
  exact mul_nonneg (by positivity) (prod_nonneg fun i _ => by unfold factor; split <;> norm_num)

lemma half_pow (m n : ℕ) :
    1 + ((m:ℝ) - n)/2 ≤ (2:ℝ)^m * (1/2:ℝ)^n := by
  rcases le_total m n with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,← mul_assoc,← mul_pow]
    norm_num
    rcases d with _|_|d
    · norm_num
    · norm_num
    · push_cast
      exact le_trans (b := 0) (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,mul_right_comm,← mul_pow]
    norm_num
    have := Nat.lt_two_pow_self (n := d)
    have : (d:ℝ)+1 ≤ 2^d := by exact_mod_cast this
    linarith

lemma score_lower (k : ℕ) (b : ZMod 2) (z : Bits B) :
    1 + (24*k - ∑ i, hits b (z i))/2 ≤ score k b z := by
  classical
  have h := half_pow (24*k) (univ.filter fun i => z i = b).card
  simpa [score,hits,factor,← prod_filter,← sum_filter] using h

/-- Average over a uniform binary window by factoring a finite product.
Both tails use the same test, exchanging the two bit values.
Paper: `lem:outer-seeds`.

[Final Version, Translation windows, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem score_bound [DecidableEq B] (k : ℕ) (h : Fintype.card B = 96*k) (b : ZMod 2) :
    (𝔼 z : Bits B, score k b z) ≤ (1/128:ℝ)^k := by
  have val : (∑ x, factor b x) = 3/2 := by
    have eq : (univ : Finset (ZMod 2)) = {0,1} := by decide
    rw [eq,sum_insert (by decide),sum_singleton]
    have hb : b = 0 ∨ b = 1 := by revert b; decide
    rcases hb with rfl|rfl <;> norm_num [factor]
  rw [Fintype.expect_eq_sum_div_card]
  unfold score
  rw [← Finset.mul_sum,← Fintype.prod_sum (fun (_ : B) x => factor b x)]
  simp only [val,prod_const,card_univ,Bits,Fintype.card_fun,ZMod.card,h,Nat.cast_pow,
    Nat.cast_ofNat,pow_mul,← mul_pow,← div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Auxiliary. -/
abbrev Batch (I : Type) := Fin 96 → Bits I

variable (R : Equiv.Perm I) (y : Bits I)

/-- Auxiliary. -/
def window (k : ℕ) (u : Equiv.Perm I) : Batch I →+ Bits (Fin 96 × Fin k) where
  toFun x p := observations R y k (x p.1 ∘ u.symm) p.2
  map_zero' := by
    funext p
    change observations R y k 0 p.2 = 0
    rw [map_zero]; rfl
  map_add' x z := by
    funext p
    change observations R y k (x p.1 ∘ u.symm + z p.1 ∘ u.symm) p.2 = _
    rw [map_add]; rfl

/-- Paper: `lem:outer-seeds`.

[Final Version, Translation windows, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem window_uniform {k : ℕ} (h : width R y k) (u : Equiv.Perm I) :
    Function.Surjective (window R y k u) := by
  intro z
  choose x hx using fun i => h.1 (fun j => z (i,j))
  refine ⟨fun i => x i ∘ u,?_⟩
  funext p
  simp [window,Function.comp_assoc,hx]

end
end PcpForPpad.Outer.Seeds
