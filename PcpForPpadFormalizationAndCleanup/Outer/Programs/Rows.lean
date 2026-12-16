import PcpForPpadFormalizationAndCleanup.Outer.Programs.Interpolation
import PcpForPpadFormalizationAndCleanup.Outer.Programs.Lines
import PcpForPpadFormalizationAndCleanup.Remainder

namespace PcpForPpad.Outer.Program
open Finset Polynomial Walk
noncomputable section

variable {K A T : Type} [Field K] [Fintype T] {ℓ n : ℕ} (ω : K)
  (d : T → K) (S : T → Finset A) (f : T → A → ArrayK ℓ K)

/-- Auxiliary. -/
def equation (x : Address ℓ) := ∑ t, d t * ∏ a ∈ S t, f t a x

/-- Auxiliary. -/
def rowPoly := ∑ t, C (d t) * ∏ a ∈ S t, interpolate ℓ ω (f t a)

/-- Auxiliary. -/
def remainder := rowPoly ω d S f %ₘ (X^(2^ℓ) - 1)

/-- Occurrences within each monomial are separate, even when the arrays agree.
Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem rows (h : IsPrimitiveRoot ω (2^ℓ)) (h2 : (2:K) ≠ 0) :
    remainder ω d S f = 0 ↔ ∀ x, equation d S f x = 0 := by
  have he (x : Address ℓ) : (rowPoly ω d S f).eval (ω^val x) = equation d S f x := by
    simp [rowPoly,equation,eval_finsetSum,eval_prod,interpolate_value h h2]
  rw [remainder,modByMonic_X_pow_sub_one_eq_zero_iff (by positivity) h]
  constructor
  · intro hr x
    rw [← he]
    exact hr _ (digit x).isLt
  · intro hx j hj
    have hu := he (digit.symm ⟨j,hj⟩)
    simpa [val,hx] using hu

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem remainder_degree : (remainder ω d S f).natDegree < 2^ℓ := by
  have he : (X^(2^ℓ) - 1 : K[X]).natDegree = 2^ℓ := by
    rw [← C_1,natDegree_X_pow_sub_C]
  have hm : (X^(2^ℓ) - 1 : K[X]).Monic := by
    simpa using monic_X_pow_sub_C (1:K) (show (2:ℕ)^ℓ ≠ 0 by positivity)
  have hn : (X^(2^ℓ) - 1 : K[X]) ≠ 1 := by
    intro ht
    rw [ht,natDegree_one] at he
    exact (by positivity : 0 < (2:ℕ)^ℓ).ne he
  exact (natDegree_modByMonic_lt _ hm hn).trans_eq he

variable {G D : Type} [Fintype G] [Fintype D] [Nonempty G] [Nonempty D]
  {P : Walk G D} {B : Bool → LocalCode D K} {J : Set D}
  {W : D → (Unit → K) ≃ₗ[K] (Unit → K)} {l δ : ℝ}

/-- One false row forces a full shared-line gap, irrespective of the row count.
Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem row_gap (h : IsPrimitiveRoot ω (2^ℓ)) (h2 : (2:K) ≠ 0)
    (idx : G → Fin (2^n)) (hs : Function.Surjective idx) (hm : ℓ ≤ n)
    (hp : P.Contracts l) (hl : 0 ≤ l) (hd : ∀ b, Separated (B b).valid δ)
    (hj : J.Nonempty) {x y : Line G D Unit K}
    (hx : Certifies P W B J x (fun k _ => (remainder ω d S f).coeff (idx k).val))
    (hy : Certifies P W B J y 0) (bad : ∃ i, equation d S f i ≠ 0) :
    (δ-l)/4 ≤ density (failed x y) := by
  apply hx.gap hy hp hl hd hj
  intro he
  have hn := mt (rows ω d S f h h2).mp (not_forall.mpr bad)
  have hb : (remainder ω d S f).natDegree < 2^n :=
    (remainder_degree ω d S f).trans_le (Nat.pow_le_pow_right (by decide) hm)
  obtain ⟨k,hk⟩ := hs ⟨_,hb⟩
  have hc := congrFun (congrFun he k) ()
  simp only [hk,Pi.zero_apply] at hc
  exact hn (leadingCoeff_eq_zero.mp hc)

end
end PcpForPpad.Outer.Program
