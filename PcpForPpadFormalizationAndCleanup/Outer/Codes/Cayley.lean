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

/-- Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem block_bias : ∃ a : Seeds.Batch (Point p), Bias (pointAction p) a := by
  classical
  obtain ⟨r,h⟩ := rotation p
  have hr : Seeds.Transitive (pointAction p r) := by
    intro i j
    obtain ⟨n,hn⟩ := h i j
    exact ⟨n,by rw [← map_pow]; exact hn⟩
  obtain ⟨_,_,a,_,ha⟩ := Seeds.seed_search (pointAction p) r hr
    (Fintype.equivFin (Seeds.Batch (Point p))).symm
  exact ⟨a,ha⟩

/-- Auxiliary. -/
abbrev SeedLabel := Fin 96 × Fin 96 × Fin 96

/-- Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem product_bias {r : ℕ} (L : IndexGroup r) :
    ∃ b : SeedLabel → Bits L.Bit, Bias L.perm b := by
  obtain ⟨a,ha⟩ := block_bias L.a
  obtain ⟨b,hb⟩ := block_bias L.b
  obtain ⟨c,hc⟩ := block_bias L.c
  have hp : L.perm = join (pointAction L.a) (join (pointAction L.b) (pointAction L.c)) := by
    ext x (i|i|i) <;> rfl
  rw [hp]
  have h := join_bias ha (join_bias hb hc)
  exact ⟨_,h⟩

/-- Auxiliary. -/
abbrev OuterLabel (k : ℕ) := (Fin k → HLabel) × SeedLabel × (Fin k → HLabel)

/-- Auxiliary. -/
abbrev Paired (D : Type) (n : ℕ) := (Fin n → D) × (Fin n → D)

/-- Auxiliary. -/
instance gammaFintype [DecidableEq I] (ρ : G →* Equiv.Perm I) : Fintype (Gamma ρ) :=
  Fintype.ofEquiv _ (standard ρ).symm

/-- Auxiliary. -/
def SymmetricList {Y : Type} [Group Y] [Fintype Y] (D : Type) [Fintype D] (n : ℕ) (l : ℝ) :=
  ∃ a : Paired D n → Y, (∀ i, a i.swap = (a i)⁻¹) ∧ (cayley a).Contracts l

lemma paired_bound {s l : ℝ} (a : D → G) (hs : 0 ≤ s)
    (h : (cayley a).Contracts s) {n : ℕ} (hn : s^n < l) :
    SymmetricList (Y := G) D n l := by
  obtain ⟨u,hu,hu'⟩ := symmetric_power a hs h n
  exact ⟨u,hu,hu'.mono hn.le⟩

/-- Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem expansion (hbg : BGElementaryGap) {l : ℝ} (hl : 0 < l) :
    ∃ k n m : ℕ, ∀ {r : ℕ} (L : IndexGroup r) [DecidableEq L.Bit],
      SymmetricList (Y := L.H) HLabel m l ∧
      SymmetricList (Y := Gamma L.perm) (OuterLabel k) n l := by
  obtain ⟨s,hs,hlt,h⟩ := projective_gap hbg
  obtain ⟨k,_,hk⟩ := power_length hs hlt (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨n,_,hn⟩ := power_length (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) hl
  obtain ⟨m,_,hm⟩ := power_length hs hlt hl
  refine ⟨k,n,m,fun {r} L _ => ?_⟩
  obtain ⟨a,ha⟩ := h L
  obtain ⟨b,hb⟩ := product_bias L
  have hw : (cayley (words a k)).Contracts (s^k) := by rw [words_eq]; exact ha.power hs k
  have hc := (combined_gap L.perm (words a k) b hw (by positivity) hb).mono
    (by linarith : 1/2 + 2*s^k ≤ 3/4)
  exact ⟨paired_bound a hs ha hm,paired_bound (D := OuterLabel k) _ (by norm_num) hc hn⟩

end
end PcpForPpad.Outer
