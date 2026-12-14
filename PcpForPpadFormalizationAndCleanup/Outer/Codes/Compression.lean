import PcpForPpadFormalizationAndCleanup.Outer.Codes.Walsh
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Expansion
import PcpForPpadFormalizationAndCleanup.Expanders.Replica

namespace PcpForPpad.Outer
open Walk Finset
open scoped BigOperators
noncomputable section

variable {V H D B : Type} [Fintype V] [Fintype H] [Nonempty H] [Fintype D] [Nonempty D]
  [Fintype B] [Nonempty B]

/-- Auxiliary. -/
def project (f : V × H → ℝ) (x : V × H) := 𝔼 u, f (x.1,u)

lemma decompose (f : V × H → ℝ) :
    ‖vec (project f)‖ ≤ ‖vec f‖ ∧ ‖vec (f - project f)‖ ≤ ‖vec f‖ := by
  have e := (replicaConst V H).norm_sq_eq_add_norm_sq_starProjection (vec f)
  rw [Submodule.starProjection_orthogonal_val,starProjection_replicaConst] at e
  have he : replicaMean (vec f) = vec (project f) := by
    ext; simp [project,replicaMean,Fintype.expect_eq_sum_div_card]
  rw [he] at e
  change ‖vec f‖ ^ 2 = ‖vec (project f)‖ ^ 2 + ‖vec (f-project f)‖ ^ 2 at e
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    nlinarith [sq_nonneg ‖vec (project f)‖,sq_nonneg ‖vec (f-project f)‖]

lemma approximate {P : Walk H D} {l : ℝ} (h : P.Contracts l) (hl : 0 ≤ l)
    (f : V × H → ℝ) : ‖vec ((P.rows V).avg f - project f)‖ ≤ l * ‖vec f‖ := by
  have e : (P.rows V).avg f - project f = (P.rows V).avg (f - project f) := by
    ext; simp [avg,project,rows,expect_sub_distrib]
  rw [e]
  apply le_trans _ (mul_le_mul_of_nonneg_left (decompose f).2 hl)
  apply h.rows hl
  intro i
  simp [project,expect_sub_distrib]

lemma move_bound (P : Walk V D) (f g : V → ℝ) :
    ‖vec (P.avg f - P.avg g)‖ ≤ ‖vec (f-g)‖ := by
  rw [show P.avg f - P.avg g = P.avg (f-g) by ext; simp [avg,expect_sub_distrib]]
  exact P.nonexpansive _

/-- Auxiliary. -/
def sandwich (P : Walk H D) (T : Walk (V × H) B) : Walk (V × H) (D × B × D) :=
  fun i => (P.rows V i.1).trans ((T i.2.1).trans (P.rows V i.2.2))

/-- The two approximate projections each cost one copy of the subgroup
contraction. The middle translation is a contraction on all functions.
Paper: `lem:outer-walsh`.

[Final Version, Compression of a walk, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem compress {P : Walk H D} (T : Walk (V × H) B) {l : ℝ} (h : P.Contracts l)
    (hl : 0 ≤ l) (hm : ∀ f, (𝔼 x, f x) = 0 →
      ‖vec (project (T.avg (project f)))‖ ≤ 1/2 * ‖vec f‖) :
    (sandwich P T).Contracts (1/2+2*l) := by
  intro f hf
  let Q := P.rows V
  have e : (sandwich P T).avg f = Q.avg (T.avg (Q.avg f)) := by
    funext x
    unfold avg
    rw [expect_pair]
    simp_rw [expect_pair]
    rfl
  rw [e]
  let a := vec (Q.avg (T.avg (Q.avg f)))
  let b := vec (Q.avg (T.avg (project f)))
  let c := vec (project (T.avg (project f)))
  have ab : ‖a-b‖ ≤ l * ‖vec f‖ := (move_bound Q _ _).trans
    ((move_bound T _ _).trans (approximate h hl f))
  have bc : ‖b-c‖ ≤ l * ‖vec f‖ := (approximate h hl _).trans
    (mul_le_mul_of_nonneg_left ((T.nonexpansive _).trans (decompose f).1) hl)
  have hc : ‖c‖ ≤ 1/2 * ‖vec f‖ := hm f hf
  change ‖a‖ ≤ _
  linarith [norm_le_norm_sub_add a b,norm_le_norm_sub_add b c]


section
variable {I : Type} [Fintype I] [DecidableEq I] [Group H]
  (ρ : H →* Equiv.Perm I) (a : D → H) (b : B → Bits I)

/-- Auxiliary. -/
def translate : Walk (Bits I × H) B := fun i =>
  Function.Involutive.toPerm (fun x => (x.1 + shift ρ x.2 (b i),x.2))
    (fun x => by simp [add_assoc,twice])

omit [Nonempty B] in
/-- Paper: `lem:outer-walsh`.

[Final Version, Compression of a walk, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem compressed_bound (bias : ∀ ν : Bits I, ν ≠ 0 →
    |𝔼 g, 𝔼 i, walsh ℝ ν (shift ρ g (b i))| ≤ 1/2) (f : Bits I × H → ℝ)
    (hf : (𝔼 x, f x) = 0) :
    ‖vec (project ((translate ρ b).avg (project f)))‖ ≤ 1/2 * ‖vec f‖ := by
  let m := fun x => 𝔼 u, f (x,u)
  let t := fun i : H × B => shift ρ i.1 (b i.2)
  have hc : (translations t).Contracts (1/2) := by
    apply translation_contraction _ (by norm_num)
    intro ν hn
    rw [expect_pair]
    exact bias _ hn
  have he : project ((translate ρ b).avg (project f)) =
      fun x => (translations t).avg m x.1 := by
    funext x
    unfold project avg
    rw [expect_pair (fun i => m (translations t i x.1))]
    rfl
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (decompose f).1 (by norm_num : (0:ℝ) ≤ 1/2))
  have lift (g : Bits I → ℝ) :
      ‖vec (fun x : Bits I × H => g x.1)‖^2 = Fintype.card H * ‖vec g‖^2 := by
    rw [Walk.norm_sq,Walk.norm_sq,Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  have hs := pow_le_pow_left₀ (norm_nonneg _) (hc m ((expect_pair f).symm.trans hf)) 2
  rw [mul_pow] at hs
  apply le_of_sq_le_sq _ (by positivity)
  change _ ≤ (1/2 * ‖vec (fun x : Bits I × H => m x.1)‖)^2
  rw [lift,mul_pow,lift,mul_left_comm ((1/2:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- Auxiliary. -/
def standard : Gamma ρ ≃ Bits I × H where
  toFun x := (x.left.toAdd,x.right)
  invFun x := ⟨Multiplicative.ofAdd x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Auxiliary. -/
def combined (i : D × B × D) : Gamma ρ :=
  ⟨Multiplicative.ofAdd (shift ρ (a i.1) (b i.2.1)),a i.1 * a i.2.2⟩

omit [Fintype I] [DecidableEq I] [Fintype H] [Fintype D] [Fintype B] [Nonempty H]
  [Nonempty B] [Nonempty D] in
lemma combined_eq :
    cayley (combined ρ a b) = (sandwich (cayley a) (translate ρ b)).transport (standard ρ) := by
  funext i
  apply Equiv.ext
  intro x
  change (⟨Multiplicative.ofAdd (x.left.toAdd + shift ρ x.right
    (shift ρ (a i.1) (b i.2.1))), x.right * (a i.1 * a i.2.2)⟩ : Gamma ρ) =
    ⟨Multiplicative.ofAdd (x.left.toAdd + shift ρ (x.right*a i.1) (b i.2.1)),
      x.right * a i.1 * a i.2.2⟩
  rw [shift_mul,mul_assoc]

/-- Paper: `lem:outer-walsh`.

[Final Version, Compression of a walk, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem combined_gap [Fintype (Gamma ρ)] {l : ℝ} (h : (cayley a).Contracts l) (hl : 0 ≤ l)
    (bias : ∀ ν : Bits I, ν ≠ 0 → |𝔼 g, 𝔼 i, walsh ℝ ν (shift ρ g (b i))| ≤ 1/2) :
    (cayley (combined ρ a b)).Contracts (1/2+2*l) := by
  rw [combined_eq]
  exact (compress _ h hl (compressed_bound ρ b bias)).transport _

end
end
end PcpForPpad.Outer
