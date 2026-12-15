import PcpForPpadFormalizationAndCleanup.Outer.Codes.Compression
import PcpForPpadFormalizationAndCleanup.Outer.Codes.SeedSearch

namespace PcpForPpad.Outer
open Finset Walk
open scoped BigOperators
noncomputable section

variable {I J G H D B : Type} [Group G] [Group H]

/-- Auxiliary. -/
def join (ρ : G →* Equiv.Perm I) (σ : H →* Equiv.Perm J) :
    G × H →* Equiv.Perm (I ⊕ J) where
  toFun g := Equiv.sumCongr (ρ g.1) (σ g.2)
  map_one' := by ext (x|x) <;> simp
  map_mul' g h := by ext (x|x) <;> simp

variable [Fintype I] [Fintype J] [Fintype G] [Fintype H] [Fintype D] [Fintype B]
  [Nonempty D] [Nonempty B]

/-- Auxiliary. -/
def Bias (ρ : G →* Equiv.Perm I) (a : D → Bits I) :=
  ∀ y : Bits I, y ≠ 0 → |𝔼 g, 𝔼 i, walsh ℝ y (shift ρ g (a i))| ≤ 1/2

omit [Nonempty D] [Nonempty B] in
lemma sign_sum (y x : Bits (I ⊕ J)) :
    walsh ℝ y x = walsh ℝ (y ∘ Sum.inl) (x ∘ Sum.inl) *
      walsh ℝ (y ∘ Sum.inr) (x ∘ Sum.inr) := by
  unfold walsh dotBit
  rw [Fintype.sum_sum_type,ZMod.val_add,← pow_add,← neg_one_pow_eq_pow_mod_two]
  rfl

lemma bias_bound (ρ : G →* Equiv.Perm I) (a : D → Bits I) (y : Bits I) :
    |𝔼 g, 𝔼 i, walsh ℝ y (shift ρ g (a i))| ≤ 1 := by
  apply (abs_expect_le _ _).trans
  apply expect_le univ_nonempty
  intro g _
  apply (abs_expect_le _ _).trans
  simp [walsh]

/-- Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem join_bias {ρ : G →* Equiv.Perm I} {σ : H →* Equiv.Perm J}
    {a : D → Bits I} {b : B → Bits J} (ha : Bias ρ a) (hb : Bias σ b) :
    Bias (join ρ σ) (fun d : D × B => Sum.elim (a d.1) (b d.2)) := by
  intro y hy
  let f := fun g i => walsh ℝ (y ∘ Sum.inl) (shift ρ g (a i))
  let t := fun g i => walsh ℝ (y ∘ Sum.inr) (shift σ g (b i))
  have eq (g : G × H) (i : D × B) :
      walsh ℝ y (shift (join ρ σ) g (Sum.elim (a i.1) (b i.2))) = f g.1 i.1 * t g.2 i.2 := by
    rw [sign_sum]
    rfl
  simp_rw [eq,expect_pair,← mul_expect,← expect_mul]
  simp_rw [← mul_expect,← expect_mul]
  rw [abs_mul]
  by_cases hn : y ∘ Sum.inl = (0 : Bits I)
  · have hn' : y ∘ Sum.inr ≠ (0 : Bits J) := by
      intro h
      exact hy (funext fun s => Sum.rec (fun i => congrFun hn i) (fun j => congrFun h j) s)
    exact (mul_le_mul (bias_bound ρ a _) (hb _ hn') (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · exact (mul_le_mul (ha _ hn) (bias_bound σ b _) (abs_nonneg _) (by norm_num)).trans_eq
      (mul_one _)

variable (p : ℕ) [Fact p.Prime]

/-- Auxiliary. -/
instance pointFintype : Fintype (Point p) := Fintype.ofFinite _

/-- Auxiliary. -/
instance pointNonempty : Nonempty (Point p) := Nat.card_pos_iff.mp
  (by rw [point_count]; omega) |>.1

/-- Auxiliary. -/
def pointAction : Factor p →* Equiv.Perm (Point p) := MulAction.toPermHom _ _

/-- Auxiliary. -/
abbrev SeedLabel := Fin 96 × Fin 96 × Fin 96

/-- Auxiliary. -/
abbrev OuterLabel (k : ℕ) := (Fin k → HLabel) × SeedLabel × (Fin k → HLabel)

/-- Auxiliary. -/
abbrev Paired (D : Type) (n : ℕ) := (Fin n → D) × (Fin n → D)

/-- Auxiliary. -/
instance gammaFintype [DecidableEq I] (ρ : G →* Equiv.Perm I) : Fintype (Gamma ρ) :=
  Fintype.ofEquiv _ (standard ρ).symm

end
end PcpForPpad.Outer
