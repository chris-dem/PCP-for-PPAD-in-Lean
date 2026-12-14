import PcpForPpadFormalizationAndCleanup.Geometry.Estimator

namespace PcpForPpad
namespace Geo
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι]
variable {k : ℕ} {g : PathData k} {E : Word k → ι → Bool} {d : ℝ}
open Kind
open Leg
variable {a τ : ℝ} {e f l m : Leg k} {t s : ℝ}
variable {p q : Frame ι} {x y : Base ι}

variable {m n L b : ℕ} {η ε : ℝ} {Ω : Type} [Fintype Ω]

/-- Auxiliary. All choices preceding sample counts and bit-error budgets. -/
def tuned (d a τ ε η : ℝ) (n b : ℕ) :=
  precision d a τ (ε/8) η ∧ 0 < n ∧ 96*(1/(2*(n:ℝ))) ≤ η ∧ 1/(2*(2:ℝ)^b) ≤ ε/8

/-- Paper: `lem:geo-procedures`.

[Final Version, Geometric procedures, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem tune (H : Scales d a τ) (hε : 0 < ε) : ∃ η n b, tuned d a τ ε η n b := by
  obtain ⟨η,hη⟩ := precision_exists H (show 0 < ε/8 by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (48/η)
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (4/ε) (by norm_num : (1:ℝ) < 2)
  have he := hη.1
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  refine ⟨η,n,b,hη,by exact_mod_cast hn',?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ he).mp hn]
  · rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).mp hb]

/-- Auxiliary. -/
abbrev Call (m n : ℕ) := Option Bool ⊕ (Option (Fin m) × (Fin 4 ⊕ Fin 7)) ⊕ Option (Index n)

/-- Auxiliary. The addresses are fixed before any output is selected. -/
structure Trial (ι : Type) (m L : ℕ) where
  index : Fin 4 × ι
  addr : Fin m → ι
  table : Table m L

/-- A symbolic role is reserved whenever some correct decision could use it.
This set is independent of the trial.
Paper: `def:access`.

[Final Version, Local access model, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
def possible (D : Dictionary g E τ) (x : Base ι) (ξ : ℝ) (l : Fin 7) :=
  ∃ f, (∀ j, D.validates x ξ f j) ∧ D.incidents x ξ f ∧
    let R := f.reserve (D.words x ξ)
    needed R.out R.inc R.turn l

namespace Trial

variable (T : Trial ι m L) (D : Dictionary g E τ) (x : Base ι) (ξ a η : ℝ)

/-- Auxiliary. -/
def reserve := T.table.flags.reserve (D.words x ξ)

/-- Auxiliary. -/
def site (j : Option (Fin m)) := j.elim T.index.2 T.addr

/-- The good events are indexed by fixed roles. Rejected words and absent
edges impose no bit requirement.
Paper: `lem:geo-procedures`.

[Final Version, Geometric procedures, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
def good : Call m n → Prop
  | .inl none => D.incidents x ξ T.table.flags
  | .inl (some j) => D.validates x ξ T.table.flags j
  | .inr (.inl (j,.inl l)) => |(T.table.row j).value l - x (l,T.site j)| ≤ η/100
  | .inr (.inl (j,.inr l)) =>
    possible D x ξ l → (T.table.row j).bits l = E (D.words x ξ l) (T.site j)
  | .inr (.inr none) => |(𝔼 j, x (3,T.addr j)) - height x| ≤ η/2
  | .inr (.inr (some j)) =>
    let p := piece E a (slots (D.words x ξ) j.1) (grid j.2)
    |(𝔼 r, cost x p (T.addr r)) - score x p| ≤ η/2

/-- Auxiliary. -/
def error (g : PathData k) (E : Word k → ι → Bool) (x : Base ι) (a τ : ℝ) (n b : ℕ) :=
  T.table.estimate a τ n b T.index.1 - field g E a τ x T.index

lemma trial_good [Nonempty ι] [NeZero m] (h : Regular g) (hs : Separated g E d)
    (H : Scales d a τ) (hx : inCube x) (hf : FarFromEndpoints g.endpoint (endpoint g E a) τ x)
    (hξ : ξ ∈ Set.Icc (2/5:ℝ) (3/5)) (hL : 0 < L)
    (hp : tuned d a τ ε η n b) (hg : ∀ c : Call m n, T.good D x ξ a η c) :
    |T.error g E x a τ n b| ≤ ε/4 := by
  rw [show ε/4 = 2*(ε/8) by ring]
  exact good_estimate h hs H hx hf hp.1 hp.2.1 hp.2.2.1 hL hp.2.2.2
    T.table (D.words x ξ) T.addr T.index
    (D.reserve_ok x ξ h hξ T.table.flags (fun j => hg (.inl (some j))) (hg (.inl none)))
    (fun j => ⟨fun l => hg (.inr (.inl (j,.inl l))),fun l hl => hg (.inr (.inl (j,.inr l)))
      ⟨T.table.flags,fun b => hg (.inl (some b)),hg (.inl none),hl⟩⟩)
    (hg (.inr (.inr none))) (fun j _ => hg (.inr (.inr (some j))))

end Trial

/-- A union bound for arbitrary dependencies among the calls. -/
lemma charge_calls {C : Type} [Fintype C] (P : Law Ω) (err : Ω → ℝ)
    (good : Ω → C → Prop) {B : ℝ} {ρ : C → ℝ}
    (h₁ : ∀ r, |err r| ≤ B) (h₂ : ∀ r, (∀ c, good r c) → |err r| ≤ ε)
    (h₃ : ∀ c, risk P (fun r => ¬ good r c) ≤ ρ c) :
    P.moment (fun r => |err r|^2) ≤ ε^2+B^2*(∑ c, ρ c) := by
  classical
  let f (c : C) (r : Ω) : ℝ := if ¬ good r c then 1 else 0
  have h₀ (c r) : 0 ≤ f c r := by unfold f; split <;> norm_num
  have pt (r) : |err r|^2 ≤ ε^2 + B^2 * ∑ c, f c r := by
    by_cases h : ∀ c, good r c
    · exact (pow_le_pow_left₀ (abs_nonneg _) (h₂ r h) 2).trans
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sum_nonneg fun c _ => h₀ c r)))
    push Not at h
    obtain ⟨c,hc⟩ := h
    have H : 1 ≤ ∑ j, f j r := by
      simpa [f,hc] using single_le_sum (f := fun j => f j r) (fun j _ => h₀ j r) (mem_univ c)
    nlinarith only [pow_le_pow_left₀ (abs_nonneg _) (h₁ r) 2,sq_nonneg ε,
      mul_le_mul_of_nonneg_left H (sq_nonneg B)]
  have total : ∑ r, (P.mass r : ℝ) = 1 := by exact_mod_cast P.total
  have cost : ∑ c, P.moment (f c) ≤ ∑ c, ρ c := by
    apply sum_le_sum
    intro c _
    convert h₃ c using 1
    unfold risk
    congr 1
    ext r
    by_cases h : good r c <;> simp [h,f]
  calc
    _ ≤ ∑ r, (P.mass r : ℝ) * (ε^2 + B^2 * ∑ c, f c r) :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (pt r) (by exact_mod_cast P.nonneg r)
    _ = ε^2 + B^2 * ∑ c, P.moment (f c) := by
      simp only [mul_add,sum_add_distrib,← sum_mul,total,one_mul,Law.moment]
      rw [sum_comm (s := (univ : Finset C))]
      simp only [mul_sum,mul_left_comm]
    _ ≤ _ := by gcongr

/-- Auxiliary. -/
def allowance (τ ε : ℝ) := ε^2/(96*(bound τ:ℝ)^2)

/-- Only row accuracy depends on the sample count.
Paper: `lem:geo-procedures`.

[Final Version, Geometric procedures, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
def budget (τ ε : ℝ) (m n : ℕ) : Call m n → ℝ
  | .inl _ => allowance τ ε / 3
  | .inr (.inl _) => allowance τ ε / (((m:ℝ)+1)*11)
  | .inr (.inr _) => allowance τ ε / (10*((n:ℝ)+1)+1)

lemma budget_pos (τ : ℝ) (hε : 0 < ε) (m n : ℕ) (c : Call m n) : 0 < budget τ ε m n c := by
  rcases c with c | c | c <;> simp only [budget,allowance,bound] <;> positivity

lemma budget_sum (τ ε : ℝ) (m n : ℕ) : ∑ c, budget τ ε m n c = 3 * allowance τ ε := by
  simp only [Fintype.sum_sum_type,budget,sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,Index]
  push_cast
  field_simp
  ring

/-- Paper: `lem:geo-procedures`.

[Final Version, Geometric procedures, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem average_accuracy [Nonempty ι] [NeZero m] (h : Regular g) (hs : Separated g E d)
    (H : Scales d a τ) (hx : inCube x) (hf : FarFromEndpoints g.endpoint (endpoint g E a) τ x)
    (D : Dictionary g E τ) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (2/5:ℝ) (3/5))
    (hL : 0 < L) (hp : tuned d a τ ε η n b)
    (P : Law Ω) (T : Ω → Trial ι m L)
    (hcall : ∀ c : Call m n, risk P (fun r => ¬ (T r).good D x ξ a η c) ≤ budget τ ε m n c) :
    4 * P.moment (fun r => |(T r).error g E x a τ n b|^2) ≤ ε^2 := by
  have hb (r) : |(T r).error g E x a τ n b| ≤ 2*(bound τ:ℝ) := by
    apply (abs_sub _ _).trans
    have hh := ((T r).table.total a τ n b (T r).index.1).1
    have hv := (geometry h hs H).2.1 x hx (T r).index
    linarith
  have he := charge_calls P _ (fun r c => (T r).good D x ξ a η c) hb
    (fun r => (T r).trial_good D x ξ a η h hs H hx hf hξ hL hp) hcall
  have hB : 0 < (bound τ:ℝ) := by unfold bound; positivity
  have eq : (2*(bound τ:ℝ))^2*(3*allowance τ ε) = ε^2/8 := by
    unfold allowance
    field_simp
    ring
  rw [budget_sum,eq] at he
  nlinarith [sq_nonneg ε]

end
end Geo
end PcpForPpad
