import PcpForPpadFormalizationAndCleanup.Expanders.Spectral
import PcpForPpadFormalizationAndCleanup.Cited
import PcpForPpadFormalizationAndCleanup.Interfaces.Data

namespace PcpForPpad
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace Walk
variable {V D I : Type} [Fintype V] [Fintype D] [Fintype I] (P : Walk V D)

/-- Counting the incoming ports counts labels, including repeated neighbors.
Paper: `lem:replicas`.

[Final Version, Lifting to replicas, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem incoming [DecidableEq V] (y : V) :
    Fintype.card {p : D × V // P p.1 p.2 = y} = Fintype.card D := by
  exact Fintype.card_congr
    { toFun := fun p => p.val.1
      invFun := fun d => ⟨(d,(P d).symm y), (P d).apply_symm_apply y⟩
      left_inv := by
        rintro ⟨⟨d,x⟩,h⟩
        change P d x = y at h
        subst y
        simp
      right_inv := fun _ => rfl }

variable [Nonempty D]

/-- Paper: `lem:replicas`.

[Final Version, Lifting to replicas, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem preserves_mean (f : Rep I V) :
    replicaMean ((P.rows I).op f) = replicaMean f := by
  ext ⟨i,x⟩
  have he := P.stationary (fun y => f (i,y))
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card] at he
  exact he

variable {P} {l : ℝ} [Nonempty V]

section
omit [Nonempty D]

/-- The same argument applies to the inner and outer arrays.
Paper: `lem:replicas`.

[Final Version, Lifting to replicas, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem Contracts.gap (h : P.Contracts l) (hl : 0 ≤ l) (f : Rep I V) :
    ‖(P.rows I).op (f - replicaMean f)‖ ≤ l * ‖f - replicaMean f‖ := by
  apply h.rows hl (f - replicaMean f)
  intro i
  simp [replicaMean, expect_sub_distrib, Fintype.expect_eq_sum_div_card]

lemma Contracts.rep_gap (h : P.Contracts l) (hl : 0 ≤ l) (f : Rep I V) :
    repNorm ((P.rows I).op (f - replicaMean f)) ≤ l * repNorm (f - replicaMean f) := by
  rw [repNorm_eq, repNorm_eq, mul_left_comm l]
  exact mul_le_mul_of_nonneg_left (h.gap hl f) (by positivity)

end

/-- Paper: `lem:replicas`.

[Final Version, Lifting to replicas, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem Contracts.mixing (h : P.Contracts l) (hl : 0 ≤ l) (I : Type) [Fintype I] :
    Mixing (P.rows (Fin 4 × I)).op (1-l) := by
  refine ⟨?_,fun f => ?_⟩
  · intro f hf
    ext ⟨i,x⟩
    change (𝔼 d, f (i,P d x)) = f (i,x)
    exact (expect_congr rfl fun d _ => hf i (P d x) x).trans (Fintype.expect_const _)
  · rw [sub_sub_cancel]; exact h.gap hl f

end Walk

open Walk

/-- Auxiliary. -/
abbrev Torus (s : ℕ) := ZMod s × ZMod s

/-- Auxiliary. -/
def twin : Fin 8 → Fin 8 := ![1,0,3,2,5,4,7,6]

lemma twin_twice : ∀ i, twin (twin i) = i := by decide

variable (s : ℕ)

lemma undo_move (i : Fin 8) (x : Torus s) : mggMove s (twin i) (mggMove s i x) = x := by
  fin_cases i <;> simp [mggMove,twin]

/-- Paper: `lem:mgg`.

[Final Version, Replica expansion, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
def mgg : Walk (Torus s) (Fin 8) := fun i =>
  ⟨mggMove s i, mggMove s (twin i), undo_move s i,
    fun x => by simpa only [twin_twice] using undo_move s (twin i) x⟩

variable [NeZero s]

/-- Paper: `lem:mgg`.

[Final Version, Replica expansion, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem mgg_symmetric : (mgg s).op.IsSymmetric :=
  (mgg s).symmetric (Function.Involutive.toPerm twin twin_twice) (fun _ => Equiv.ext fun _ => rfl)

lemma mgg_radius (hmgg : MGGNumericalRadius) (f : Torus s → ℝ) (hf : (𝔼 x, f x) = 0) :
    |⟪vec ((mgg s).avg f), vec f⟫| ≤ 5*Real.sqrt 2/8 * ‖vec f‖ ^ 2 := by
  have hz : ∑ x, f x = 0 := by
    rw [← Fintype.card_mul_expect, hf, mul_zero]
  rw [dot, norm_sq]
  simpa only [avg, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat,
    mgg, Equiv.coe_fn_mk, mul_comm] using hmgg s f hz

/-- Paper: `lem:mgg`.

[Final Version, Replica expansion, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem mgg_contraction (hmgg : MGGNumericalRadius) :
    (mgg s).Contracts (5*Real.sqrt 2/8) := by
  apply ((mgg s).contracts_iff_radius (mgg_symmetric s) (by positivity)).mpr
  exact mgg_radius s hmgg

/-- Paper: `lem:mgg`.

[Final Version, Replica expansion, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem mgg_lazy (hmgg : MGGNumericalRadius) : (mgg s).half.Contracts (99/100) := by
  refine ((mgg s).half_contracts (l := 5*Real.sqrt 2/8) (mgg_symmetric s)
    (by have := Real.sqrt_nonneg 2; linarith) ?_).mono ?_
  · intro f hf
    exact (le_abs_self _).trans (mgg_radius s hmgg f hf)
  · have hs : Real.sqrt 2 ≤ 3/2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith

/-- The power is chosen before the modulus. The degree is at least 16.
Paper: `lem:mgg`.

[Final Version, Replica expansion, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem mgg_power (hmgg : MGGNumericalRadius) :
    ∃ n : ℕ, 16 ≤ 16^n ∧ ∃ l : ℝ, 0 ≤ l ∧ l < 1/10000 ∧
      ∀ (s : ℕ) [NeZero s], ((mgg s).half.power n).Contracts l ∧
        ((mgg s).half.power n).op.IsSymmetric := by
  obtain ⟨n,hn,hlt⟩ := power_length (show (0:ℝ) ≤ 99/100 by norm_num) (by norm_num)
    (show (0:ℝ) < 1/10000 by norm_num)
  refine ⟨n, Nat.le_self_pow hn.ne' _, (99/100)^n, by positivity, hlt,
    fun s _ => ⟨(mgg_lazy s hmgg).power (by norm_num) _, ?_⟩⟩
  rw [power_op]
  exact ((mgg s).half_symmetric (mgg_symmetric s)).pow n

variable (ι : Type) [Fintype ι]

/-- Paper: `lem:mgg`.

[Final Version, Replica expansion, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
def replicaOperator := ((mgg s).half.rows (Fin 4 × ι)).op

/-- Paper: `lem:mgg`.

[Final Version, Replica expansion, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem replica_mixing (hmgg : MGGNumericalRadius) :
    Mixing (replicaOperator s ι) (1/100) := by
  rw [show (1:ℝ)/100 = 1 - 99/100 by norm_num]
  exact (mgg_lazy s hmgg).mixing (by norm_num) ι

/-- Paper: `lem:mgg`.

[Final Version, Replica expansion, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem replica_inputs (x : Rep (Fin 4 × ι) (Torus s)) (i : Fin 4 × ι) (v : Torus s) :
    replicaOperator s ι x (i,v) = ((∑ d, x (i,mggMove s d v)) + 8*x (i,v))/16 ∧
    Fintype.card {p : (Bool × Fin 8) × Torus s // (mgg s).half p.1 p.2 = v} = 16 := by
  constructor
  · change (mgg s).half.avg (fun u => x (i,u)) v = _
    rw [half_avg, avg, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [mgg, Equiv.coe_fn_mk, Nat.cast_ofNat]
    ring
  · rw [incoming]; simp

/-- Auxiliary. -/
def squareIndex (L : Layout) (h : L.lastCopy+1 = s*s) : L.Copy ≃ Torus s :=
  (finCongr h).trans (finProdFinEquiv.symm.trans
    (Equiv.prodCongr (ZMod.finEquiv s).toEquiv (ZMod.finEquiv s).toEquiv))

/-- Paper: `lem:mgg`.

[Final Version, Replica expansion, p. 17](../../paper/PCP-for-PPAD-final.pdf#page=17) -/
theorem layout_mixing (hmgg : MGGNumericalRadius) (L : Layout) (h : L.lastCopy+1 = s*s) :
    Mixing (((mgg s).half.transport (squareIndex s L h)).rows (Fin 4 × L.Bit)).op (1/100) := by
  convert ((mgg_lazy s hmgg).transport (squareIndex s L h)).mixing (by norm_num) L.Bit using 1
  norm_num

end
end PcpForPpad
