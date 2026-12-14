import PcpForPpadFormalizationAndCleanup.Outer.Codes.Correction
import PcpForPpadFormalizationAndCleanup.Foundations.Encoding

namespace PcpForPpad.Outer
open Walk Finset
open scoped BigOperators

variable {X : Type} {n : ℕ}

/-- A fixed enumeration of the whole data and control alphabet determines
a fixed-width wire symbol. Every unused bit must be zero.
Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
def wire (e : X ≃ Fin n) (pad : ℕ) (x : X) : List Bool :=
  let w := bitsLE (e x).val (e x).val
  w ++ List.replicate (bitBound n + pad - w.length) false

/-- Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem wire_length (e : X ≃ Fin n) (pad : ℕ) (x : X) :
    (wire e pad x).length = bitBound n + pad := by
  have h := length_bitsLE_le_of_lt_pow (e x).val (e x).val (bitBound n)
    (lt_of_lt_of_le (by omega : (e x).val < n+2) (Nat.le_pow_clog (by decide) _))
  simp only [wire,List.length_append,List.length_replicate]
  omega

/-- Auxiliary. -/
def unpack (e : X ≃ Fin n) (pad : ℕ) (s : List Bool) : Option X :=
  if h : Parse.value s < n then
    let x := e.symm ⟨Parse.value s,h⟩
    if wire e pad x = s then some x else none
  else none

lemma zero_suffix (s : List Bool) (k : ℕ) :
    Parse.value (s ++ List.replicate k false) = Parse.value s := by
  induction s with
  | nil => induction k <;> simp_all [List.replicate_succ,Parse.value]
  | cons b s ih => simp [Parse.value,ih]

/-- Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem unpack_iff (e : X ≃ Fin n) (pad : ℕ) (s : List Bool) (x : X) :
    unpack e pad s = some x ↔ wire e pad x = s := by
  constructor
  · unfold unpack
    split <;> simp_all
    rintro h rfl
    exact h
  · rintro rfl
    have h : Parse.value (wire e pad x) = (e x).val := by
      simp [wire,zero_suffix,Parse.value_bits]
    simp [unpack,h]

variable {V D : Type} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

/-- The comparison reads the whole control string at each end of an edge.
Paper: `lem:outer-testing`.

[Final Version, Packed comparisons, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem repeated_control [Fintype X] [DecidableEq X] {P : Walk V D} {l : ℝ}
    (hp : P.Contracts l) (hl : 0 ≤ l) (hu : l < 1) (f : V → X) :
    ∃ c, density {v | f v ≠ c} ≤ (𝔼 v, density {i | f v ≠ f (P i v)}) / (1-l) := by
  let A := fun c => {v | f v = c}
  let : Nonempty X := Nonempty.map f inferInstance
  obtain ⟨c,_,hc⟩ := exists_max_image univ (fun c => density (A c)) univ_nonempty
  have total : ∑ u, density (A u) = 1 := by
    simp [density, ← expect_sum_comm, A, hit, Set.indicator]
  have hmax : ∑ u, density (A u)^2 ≤ density (A c) := by
    calc
      _ ≤ ∑ u, density (A u) * density (A c) := sum_le_sum fun u hu' => by
        rw [sq]; exact mul_le_mul_of_nonneg_left (hc u hu') (density_nonneg _)
      _ = _ := by rw [← sum_mul,total,one_mul]
  have hcomp (g : D → X) (x : X) :
      (𝔼 i, if x = g i then (1:ℝ) else 0) + density {i | x ≠ g i} = 1 := by
    unfold density
    rw [← expect_add_distrib]
    refine (expect_congr rfl ?_).trans (Fintype.expect_const _)
    intro i _
    by_cases h : x = g i <;> simp [hit,h]
  have sum : (𝔼 v, 𝔼 i, if f v = f (P i v) then (1:ℝ) else 0) +
      (𝔼 v, density {i | f v ≠ f (P i v)}) = 1 := by
    rw [← expect_add_distrib]
    simp_rw [hcomp (fun i => f (P i _)) _]
    simp
  have comp : density (A c) + density {v | f v ≠ c} = 1 := by
    unfold density
    rw [← expect_add_distrib]
    refine (expect_congr rfl ?_).trans (Fintype.expect_const _)
    intro v _
    by_cases h : f v = c <;> simp [hit,A,h]
  refine ⟨c,(le_div_iff₀ (by linarith : 0 < 1-l)).mpr ?_⟩
  have coll := hp.collision hl f
  change _ ≤ (∑ u, density (A u)^2) + l*(1-∑ u, density (A u)^2) at coll
  nlinarith

end PcpForPpad.Outer
