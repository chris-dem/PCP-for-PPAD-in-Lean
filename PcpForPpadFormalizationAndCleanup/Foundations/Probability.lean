import PcpForPpadFormalizationAndCleanup.Problems

namespace PcpForPpad

/-- Rational random tapes, including zero-weight outcomes.
Paper: `lem:sampling`.

[Final Version, Finite sampling, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℚ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Law
variable {Ω Q : Type} [Fintype Ω] (p : Law Ω)

/-- Auxiliary. -/
def mean (X : Ω → ℚ) := ∑ i, p.mass i * X i

/-- Auxiliary. -/
def prob (E : Ω → Prop) [DecidablePred E] := p.mean (fun i => if E i then 1 else 0)

/-- Auxiliary. -/
def variance (X : Ω → ℚ) := p.mean fun i => (X i - p.mean X)^2

open scoped BigOperators

/-- Auxiliary. Keep the masses rational even for real observables. -/
def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  mass _ := (Fintype.card Ω : ℚ)⁻¹
  nonneg _ := by positivity
  total := by simp [nsmul_eq_mul, show (Fintype.card Ω : ℚ) ≠ 0 by positivity]

section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Auxiliary. -/
def moment (X : Ω → K) := ∑ i, (p.mass i : K) * X i

/-- Auxiliary. -/
def scatter (X : Ω → K) := p.moment fun i => (X i - p.moment X)^2

lemma uniform_moment [Nonempty Ω] (X : Ω → K) :
    (uniform Ω).moment X = 𝔼 i, X i := by
  simp [moment, uniform, ← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

lemma scatter_eq (X : Ω → K) :
    p.scatter X = p.moment (fun i => X i ^ 2) - (p.moment X)^2 := by
  have ht : ∑ i, (p.mass i : K) = 1 := by exact_mod_cast p.total
  have h (i : Ω) : (p.mass i : K) * (X i - p.moment X)^2 =
      p.mass i * X i ^ 2 - 2 * p.moment X * (p.mass i * X i) + p.mass i * (p.moment X)^2 := by ring
  unfold moment at h
  simp only [scatter, moment, h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ht]
  ring

lemma tail_le (X : Ω → K) (hx : ∀ i, 0 ≤ X i) (t : K) :
    t * (p.prob (fun i => t ≤ X i) : K) ≤ p.moment X := by
  unfold prob mean moment
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast p.nonneg i)
  split <;> simp_all

/-- Paper: `lem:sampling`.

[Final Version, Finite sampling, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem deviation (X : Ω → K) {t : K} (ht : 0 < t) :
    (p.prob (fun i => t ≤ |X i - p.moment X|) : K) ≤ p.scatter X / t^2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  have h := p.tail_le (fun i => (X i - p.moment X)^2) (fun i => sq_nonneg _) (t^2)
  simpa only [sq_le_sq, abs_of_pos ht] using! h

end

lemma moment_cast (X : Ω → ℚ) : p.moment (fun i => (X i : ℝ)) = (p.mean X : ℝ) := by
  simp [moment, mean]

/-- Paper: `lem:sampling`.

[Final Version, Finite sampling, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem variance_eq (X : Ω → ℚ) :
    p.variance X = p.mean (fun i => X i ^ 2) - (p.mean X)^2 :=
  p.scatter_eq X

/-- Paper: `lem:sampling`.

[Final Version, Finite sampling, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem markov (X : Ω → ℚ) (hx : ∀ i, 0 ≤ X i) (t : ℚ) :
    t * p.prob (fun i => t ≤ X i) ≤ p.mean X :=
  p.tail_le X hx t

/-- Paper: `lem:sampling`.

[Final Version, Finite sampling, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem chebyshev (X : Ω → ℚ) {t : ℚ} (ht : 0 < t) :
    p.prob (fun i => t ≤ |X i - p.mean X|) ≤ p.variance X / t^2 :=
  p.deviation X ht

/-- Auxiliary. -/
def tv (q : Law Ω) := (∑ i, |p.mass i - q.mass i|) / 2

/-- Paper: `lem:sampling`.

[Final Version, Finite sampling, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem event_le_tv (q : Law Ω) (E : Ω → Prop) [DecidablePred E] :
    |p.prob E - q.prob E| ≤ p.tv q := by
  let d := fun i => p.mass i - q.mass i
  have zero : ∑ i, d i = 0 := by simp [d, Finset.sum_sub_distrib, p.total, q.total]
  have h : 2 * (p.prob E - q.prob E) =
      ∑ i, (2 * (d i * (if E i then 1 else 0)) - d i) := by
    rw [Finset.sum_sub_distrib, zero, sub_zero, ← Finset.mul_sum]
    simp only [prob, mean, d, sub_mul, Finset.sum_sub_distrib]
  rw [tv, le_div_iff₀ (by norm_num), mul_comm, ← abs_of_pos (by norm_num : (0 : ℚ) < 2),
    ← abs_mul, h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change |_ - d i| ≤ |d i|
  split <;> simp [two_mul]

/-- Auxiliary. -/
def push [Fintype Q] [DecidableEq Q] (f : Ω → Q) : Law Q where
  mass j := p.prob (fun i => f i = j)
  nonneg j := Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (by dsimp only; split <;> norm_num)
  total := by
    unfold prob mean
    rw [Finset.sum_comm]
    simp [p.total]

end Law

/-- All nodes are defined, including answers inconsistent with the oracle.
A terminal branch returns no query at each unused depth.
Paper: `lem:sampling`.

[Final Version, Finite sampling, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
abbrev AnswerTree (Ω Q : Type) (depth : ℕ) :=
  Ω → (i : Fin depth) → Word i.val → Option Q

namespace AnswerTree
variable {Ω Q : Type} {d : ℕ} [Fintype Ω] [Fintype Q] [DecidableEq Q]
  (T : AnswerTree Ω Q d) (p : Law Ω)

/-- Auxiliary. -/
def hypothetical (i : Fin d) (a : Word i.val) := p.push fun r => T r i a

/-- Paper: `lem:sampling`.

[Final Version, Finite sampling, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem query_mass (i : Fin d) (a : Word i.val) (q : Option Q) :
    (T.hypothetical p i a).mass q = p.prob (fun r => T r i a = q) := rfl

/-- Bound the adaptive load by the sum of all unconditional loads.
Paper: `lem:sampling`.

[Final Version, Finite sampling, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem adaptive_bound (i : Fin d) (answers : Ω → Word i.val) (q : Q) :
    p.prob (fun r => T r i (answers r) = some q) ≤
      ∑ a, (T.hypothetical p i a).mass (some q) := by
  simp only [query_mass, Law.prob, Law.mean]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r _
  exact Finset.single_le_sum (f := fun a => p.mass r * (if T r i a = some q then 1 else 0))
    (fun a _ => mul_nonneg (p.nonneg r) (by split <;> norm_num)) (Finset.mem_univ (answers r))

/-- Ask a node only while the branch is live. A stop propagates through
all later depths, independently of the unused table entries.
Paper: `lem:sampling`.

[Final Version, Finite sampling, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
def history (r : Ω) (answer : Q → Bool) : (i : ℕ) → i ≤ d → Option (Word i)
  | 0, _ => some Fin.elim0
  | i+1, h => do
    let a ← history r answer i (by omega)
    let q ← T r ⟨i,h⟩ a
    return Fin.snoc a (answer q)

/-- Auxiliary. -/
def query (r : Ω) (answer : Q → Bool) (i : Fin d) : Option Q :=
  (T.history r answer i i.isLt.le).bind (T r i)

/-- Paper: `lem:sampling`.

[Final Version, Finite sampling, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem query_bound (answer : Q → Bool) (i : Fin d) (q : Q) :
    p.prob (fun r => T.query r answer i = some q) ≤
      ∑ a, (T.hypothetical p i a).mass (some q) := by
  refine le_trans ?_ (adaptive_bound T p i
    (fun r => (T.history r answer i i.isLt.le).getD 0) q)
  unfold Law.prob Law.mean
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (p.nonneg r)
  cases he : T.history r answer i i.isLt.le <;> simp [query,he]
  split <;> norm_num

end AnswerTree
end PcpForPpad
