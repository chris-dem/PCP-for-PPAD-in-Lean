import PcpForPpadFormalizationAndCleanup.Outer.Codes.Coordinates

namespace PcpForPpad.Outer
open Finset
noncomputable section
namespace Seeds

variable {I : Type} [Fintype I] (R : Equiv.Perm I) (y : Bits I)

/-- Auxiliary. -/
def sample (t : ℕ) : Bits I →ₗ[ZMod 2] ZMod 2 where
  toFun a := ∑ i, y ((R^t) i) * a i
  map_add' a b := by simp [mul_add,sum_add_distrib]
  map_smul' b a := by simp [mul_left_comm,Finset.mul_sum]

/-- Auxiliary. -/
def observations (k : ℕ) : Bits I →ₗ[ZMod 2] Bits (Fin k) :=
  LinearMap.pi fun i => sample R y i.val

/-- Auxiliary. -/
def width (k : ℕ) := Function.Surjective (observations R y k) ∧
  ¬ Function.Surjective (observations R y (k+1))

/-- Paper: `lem:outer-seeds`.

[Final Version, Translation windows, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem width_exists (hy : y ≠ 0) : ∃ k, 0 < k ∧ k ≤ Fintype.card I ∧ width R y k := by
  classical
  have fail : ∃ k, ¬ Function.Surjective (observations R y (k+1)) := by
    refine ⟨Fintype.card I,fun h => ?_⟩
    have hc := Fintype.card_le_of_surjective _ h
    simp [Bits,ZMod.card,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hc
  let k := Nat.find fail
  have hk : ¬ Function.Surjective (observations R y (k+1)) := Nat.find_spec fail
  have one : Function.Surjective (observations R y 1) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    change y i ≠ 0 at hi
    intro b
    refine ⟨Pi.single i (b 0 / y i),?_⟩
    funext j
    fin_cases j
    simp [observations,sample,Pi.single_apply]
    rw [mul_comm,div_mul_cancel₀ _ hi]
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun eq => hk (by rw [eq]; exact one)
  have sur : Function.Surjective (observations R y k) := by
    have h := not_not.mp (Nat.find_min fail (show k-1 < k by omega))
    rwa [Nat.sub_add_cancel hk0] at h
  have hc := Fintype.card_le_of_surjective _ sur
  simp [Bits,ZMod.card,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hc
  exact ⟨k,hk0,hc,sur,hk⟩

lemma kernel {k : ℕ} (h : width R y k) (v : Bits I) (hv : observations R y k v = 0) :
    sample R y k v = 0 := by
  by_contra hn
  apply h.2
  intro b
  obtain ⟨a,ha⟩ := h.1 fun i => b i.castSucc
  refine ⟨a + ((b (Fin.last k) - sample R y k a) / sample R y k v) • v,?_⟩
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp [observations]
    rw [div_mul_cancel₀ _ hn,add_sub_cancel]
  | cast j =>
    have e : sample R y j.val v = 0 := congrFun hv j
    have e' : sample R y j.val a = b j.castSucc := congrFun ha j
    simp [observations,e,e']

/-- Auxiliary. -/
def Recurs {k : ℕ} (a : Bits (Fin k)) :=
  ∀ i, y ((R^k) i) = ∑ j : Fin k, a j * y ((R^j.val) i)

/-- Paper: `lem:outer-seeds`.

[Final Version, Translation windows, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem recurrence {k : ℕ} (h : width R y k) : ∃ a : Bits (Fin k), Recurs R y a := by
  classical
  obtain ⟨g,hg⟩ := (observations R y k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h.1)
  let f := (sample R y k).comp g
  refine ⟨fun j => f (Pi.single j 1),fun i => ?_⟩
  let w : Bits I := Pi.single i 1
  let b := observations R y k w
  have he := kernel R y h (w - g b) (by
    rw [map_sub,show observations R y k (g b) = b from LinearMap.congr_fun hg b,sub_self])
  rw [map_sub,sub_eq_zero] at he
  have hb : (∑ j, b j • (Pi.single j 1 : Bits (Fin k))) = b := by
    funext j
    simp [Pi.single_apply]
  have e : sample R y k w = ∑ j, b j * f (Pi.single j 1) := by
    exact he.trans (show f b = _ from by simpa using congrArg f hb.symm)
  simpa [b,w,sample,observations,Pi.single_apply,mul_comm] using e

/-- Auxiliary. -/
def Transitive := ∀ i j : I, ∃ n : ℕ, (R^n) i = j

omit [Fintype I] in
lemma determine {k : ℕ} (hr : Transitive R) (i : I) (a : Bits (Fin k)) (z : Bits I)
    (hy : Recurs R y a) (hz : Recurs R z a)
    (he : ∀ j : Fin k, y ((R^j.val) i) = z ((R^j.val) i)) : y = z := by
  funext j
  obtain ⟨n,rfl⟩ := hr i j
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < k
    · exact he ⟨n,hn⟩
    have eq : R^n = R^k * R^(n-k) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [eq,Equiv.Perm.mul_apply,hy,hz]
    apply sum_congr rfl
    intro b _
    rw [← Equiv.Perm.mul_apply,← pow_add,ih _ (by omega)]

/-- Paper: `lem:outer-seeds`.

[Final Version, Translation windows, p. 24](../../../paper/PCP-for-PPAD-final.pdf#page=24) -/
theorem width_count [Nonempty I] (hr : Transitive R) (k : ℕ) :
    Nat.card {y : Bits I // width R y k} ≤ 4^k := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  let Y := {y : Bits I // width R y k}
  let a := fun y : Y => (recurrence R y.val y.property).choose
  let encode := fun y : Y => (a y,fun j : Fin k => y.val ((R^j.val) i))
  have hi : Function.Injective encode := by
    intro y z he
    apply Subtype.ext
    have ea : a y = a z := congrArg Prod.fst he
    apply determine R y.val hr i (a y) z.val (recurrence R y.val y.property).choose_spec
    · rw [ea]
      exact (recurrence R z.val z.property).choose_spec
    · exact fun j => congrFun (congrArg Prod.snd he) j
  apply (Nat.card_le_card_of_injective encode hi).trans_eq
  simp [Bits,← mul_pow]

end Seeds
end
end PcpForPpad.Outer
