import PcpForPpadFormalizationAndCleanup.Complexity.Bounds

namespace PcpForPpad.Charged
open Cslib.Algorithms.Lean

variable {α : Type}

/-- Auxiliary. -/
def bit (f : Bool → Bool → Bool) (x y : Bool) : TimeM ℕ Bool := ⟨f x y, 3⟩

/-- Auxiliary. -/
def arithmetic (x y : ℕ) : TimeM ℕ (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ⟨(x + y, x - y, x * y, x / y, x % y), 64 * (bitBound x + bitBound y)^2⟩

/-- Paper: `lem:charged`.

[Final Version, Charged primitives, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
theorem arithmetic_spec (x y : ℕ) :
    let a := arithmetic x y
    let w := bitBound x + bitBound y
    a.ret = (x+y,x-y,x*y,x/y,x%y) ∧ a.time = 64*w^2 ∧
    ∀ z ∈ [x+y,x-y,x*y,x/y,x%y], bitBound z ≤ w := by
  refine ⟨rfl,rfl,fun z hz => Nat.clog_le_of_le_pow ?_⟩
  have hx : x+2 ≤ 2 ^ bitBound x := Nat.le_pow_clog (by decide) _
  have hy : y+2 ≤ 2 ^ bitBound y := Nat.le_pow_clog (by decide) _
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul hx hy)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  have := Nat.div_le_self x y
  have := Nat.mod_le x y
  rw [add_mul, mul_add, mul_add]
  omega

/-- Auxiliary. -/
def loop (step : α → TimeM ℕ α) : ℕ → α → TimeM ℕ α
  | 0, x => pure x
  | k+1, x => step x >>= loop step k

/-- Paper: `lem:charged`.

[Final Version, Charged primitives, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
theorem loop_spec {step : α → TimeM ℕ α} {P : α → Prop} {B : ℕ}
    (h : ∀ x, P x → P (step x).ret ∧ (step x).time ≤ B) (k : ℕ) (x : α) (hx : P x) :
    (loop step k x).ret = (fun a => (step a).ret)^[k] x ∧
    P (loop step k x).ret ∧ (loop step k x).time ≤ k * B := by
  induction k generalizing x with
  | zero => simp [loop,hx]
  | succ k ih =>
    obtain ⟨hp,ht⟩ := h x hx
    obtain ⟨he,hp',ht'⟩ := ih _ hp
    simp only [loop, TimeM.ret_bind, TimeM.time_bind, Function.iterate_succ_apply, he, Nat.succ_mul]
    rw [he] at hp'
    exact ⟨trivial,hp',by omega⟩

/-- Auxiliary. -/
def search (test : α → TimeM ℕ Bool) (xs : List α) : TimeM ℕ (Option α) :=
  ⟨xs.find? (fun x => (test x).ret), (xs.map (fun x => (test x).time + 1)).sum⟩

/-- Paper: `lem:charged`.

[Final Version, Charged primitives, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
theorem search_spec {test : α → TimeM ℕ Bool} (xs : List α) {B : ℕ}
    (h : ∀ x ∈ xs, (test x).time ≤ B) :
    let r := search test xs
    r.time ≤ xs.length * (B+1) ∧ (r.ret = none ↔ ∀ x ∈ xs, (test x).ret ≠ true) ∧
    ∀ x, r.ret = some x → x ∈ xs ∧ (test x).ret := by
  refine ⟨?_, List.find?_eq_none, fun _ e =>
    ⟨List.mem_of_find?_eq_some e, List.find?_some (p := fun a => (test a).ret) e⟩⟩
  change (xs.map (fun x => (test x).time + 1)).sum ≤ _
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := ih (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-! Eliminate one column per round. Keep zero rows, including inconsistent
ones, so the number of row slots is unchanged throughout the computation. -/
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

/-- Auxiliary. -/
abbrev Row (K : Type) (n : ℕ) := (Fin n → K) × K

/-- Auxiliary. -/
def residual (r : Row K n) (x : Fin n → K) := (∑ j, r.1 j * x j) - r.2

/-- Auxiliary. -/
def drop (p r : Row K (n+1)) : Row K n :=
  let c := r.1 0 / p.1 0
  (fun j => r.1 j.succ - c * p.1 j.succ, r.2 - c * p.2)

/-- Auxiliary. -/
def lift (p : Row K (n+1)) (x : Fin n → K) : Fin (n+1) → K :=
  Fin.cons ((p.2 - ∑ j : Fin n, p.1 j.succ * x j) / p.1 0) x

/-- Auxiliary. -/
def pivot (rs : List (Row K (n+1))) : Row K (n+1) :=
  (rs.find? fun r => decide (r.1 0 ≠ 0)).getD 0

/-- Auxiliary. -/
def solves (rs : List (Row K n)) (x : Fin n → K) := ∀ r ∈ rs, residual r x = 0

lemma eliminate (rs : List (Row K (n+1))) (x : Fin n → K) :
    solves (rs.map (drop (pivot rs))) x ↔ solves rs (lift (pivot rs) x) := by
  simp only [solves, List.forall_mem_map]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  unfold residual lift drop
  simp [Fin.sum_univ_succ, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring_nf

lemma project (rs : List (Row K (n+1))) (x : Fin (n+1) → K) (h : solves rs x) :
    solves (rs.map (drop (pivot rs))) (fun j => x j.succ) := by
  have hp : residual (pivot rs) x = 0 := by
    unfold pivot
    cases he : rs.find? _ with
    | none => simp [residual]
    | some p => exact h p (List.mem_of_find?_eq_some he)
  simp only [solves, List.forall_mem_map]
  intro r hr
  have he := h r hr
  simp only [residual, Fin.sum_univ_succ] at he hp
  simp [residual, drop, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  by_cases hz : (pivot rs).1 0 = 0
  · have hr0 : r.1 0 = 0 := by
      unfold pivot at hz
      cases hf : rs.find? (fun a => decide (a.1 0 ≠ 0)) with
      | none => simpa using List.find?_eq_none.mp hf r hr
      | some p =>
        rw [hf] at hz
        have hne := List.find?_some hf
        simp at hne
        exact False.elim (hne hz)
    simpa [hz,hr0] using he
  · field_simp
    linear_combination (pivot rs).1 0 * he - r.1 0 * hp

/-- The per-operation charge includes storage of a field element.
Paper: `lem:charged`.

[Final Version, Charged primitives, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
def candidate (B : ℕ) : {k : ℕ} → List (Row K k) → TimeM ℕ (Fin k → K)
  | 0, _ => pure Fin.elim0
  | k+1, rs => do
    let p := pivot rs
    TimeM.tick (8 * B * (rs.length+1) * (k+1))
    let x ← candidate B (rs.map (drop p))
    return lift p x

/-- Paper: `lem:charged`.

[Final Version, Charged primitives, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
theorem candidate_spec (B : ℕ) (rs : List (Row K n)) :
    let a := candidate B rs
    (solves rs a.ret ↔ ∃ x, solves rs x) ∧ (List.ofFn a.ret).length = n ∧
    a.time ≤ 8 * B * (rs.length+1) * n^2 := by
  induction n with
  | zero =>
    simp only [candidate, TimeM.ret_pure, TimeM.time_pure, List.length_ofFn]
    exact ⟨⟨fun h => ⟨_,h⟩,fun ⟨x,h⟩ => Subsingleton.elim x Fin.elim0 ▸ h⟩,trivial,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨he,_,ht⟩ := ih (rs.map (drop (pivot rs)))
    simp only [candidate, TimeM.ret_bind, TimeM.ret_pure, List.length_ofFn, TimeM.time_bind,
      TimeM.time_tick, TimeM.time_pure, add_zero]
    refine ⟨⟨fun h => ⟨_,h⟩,fun ⟨x,h⟩ => (eliminate _ _).mp (he.mpr ⟨_,project _ _ h⟩)⟩,trivial,?_⟩
    rw [List.length_map] at ht
    apply (Nat.add_le_add_left ht _).trans
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by nlinarith)

/-- Auxiliary. -/
def solve (B : ℕ) (rs : List (Row K n)) : TimeM ℕ (Option (Fin n → K)) := do
  let x ← candidate B rs
  TimeM.tick (4 * B * rs.length * (n+1))
  return if rs.all (fun r => decide (residual r x = 0)) then some x else none

/-- Paper: `lem:charged`.

[Final Version, Charged primitives, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
theorem solve_spec (B : ℕ) (rs : List (Row K n)) :
    let a := solve B rs
    (a.ret.isSome ↔ ∃ x, solves rs x) ∧
    (∀ x, a.ret = some x → solves rs x) ∧
    a.time ≤ 8 * B * (rs.length+1) * n^2 + 4 * B * rs.length * (n+1) := by
  obtain ⟨he,_,ht⟩ := candidate_spec B rs
  simp only [solve, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
    TimeM.time_pure, add_zero, List.all_eq_true, decide_eq_true_eq]
  rw [← he]
  unfold solves
  split <;> simp_all

/-- Auxiliary. A common width for the unsigned magnitudes, with a separate sign. -/
def ratWidth (q : ℚ) := bitBound (max q.num.natAbs q.den)

/-- Pay for cross-products, division with reduction and comparison.
Paper: `lem:charged`.

[Final Version, Charged primitives, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
def rational (x y : ℚ) : TimeM ℕ (ℚ × ℚ × ℚ × ℚ × Bool) :=
  ⟨(x+y,x-y,x*y,x/y,decide (x ≤ y)), 256 * (ratWidth x + ratWidth y + 1)^3⟩

/-- Paper: `lem:charged`.

[Final Version, Charged primitives, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
theorem rational_spec (x y : ℚ) :
    let a := rational x y
    let l := ratWidth x + ratWidth y + 1
    a.ret = (x+y,x-y,x*y,x/y,decide (x ≤ y)) ∧ a.time = 256*l^3 ∧
    ∀ z ∈ [x+y,x-y,x*y,x/y], ratWidth z ≤ l := by
  refine ⟨rfl,rfl,fun z hz => ?_⟩
  have hh : Height.mulHeight₁ z ≤ 2 * Height.mulHeight₁ x * Height.mulHeight₁ y := by
    have hu : Height.totalWeight ℚ = 1 := by simp [NumberField.totalWeight_eq_finrank]
    have hm (r : ℚ) : Height.mulHeight₁ (x*r) ≤ 2 * Height.mulHeight₁ x * Height.mulHeight₁ r :=
      (Height.mulHeight₁_mul_le x r).trans (by
        have := Height.mulHeight₁_nonneg x
        have := Height.mulHeight₁_nonneg r
        gcongr; linarith)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · simpa only [hu,pow_one] using Height.mulHeight₁_add_le x y
    · simpa only [hu,pow_one] using Height.mulHeight₁_sub_le x y
    · exact hm _
    · rw [div_eq_mul_inv]
      simpa only [Height.mulHeight₁_inv] using hm y⁻¹
  simp only [Rat.mulHeight₁_eq_max] at hh
  have hb : max z.num.natAbs z.den ≤ 2 * max x.num.natAbs x.den * max y.num.natAbs y.den :=
    by exact_mod_cast hh
  unfold ratWidth bitBound
  apply Nat.clog_le_of_le_pow
  rw [pow_succ,pow_add]
  apply le_trans _ (Nat.mul_le_mul_right 2 (Nat.mul_le_mul
    (Nat.le_pow_clog (by decide : 1 < 2) (max x.num.natAbs x.den + 2))
    (Nat.le_pow_clog (by decide : 1 < 2) (max y.num.natAbs y.den + 2))))
  rw [add_mul,mul_add,mul_add]
  rw [mul_assoc] at hb
  omega

/-- Tabulate precisely once per index, including the empty vector.
Paper: `lem:charged`.

[Final Version, Charged primitives, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
def enumerate {m : ℕ} (f : Fin m → TimeM ℕ α) : TimeM ℕ (Vector α m) :=
  ⟨Vector.ofFn (fun i => (f i).ret), ∑ i, (f i).time⟩

/-- Paper: `lem:charged`.

[Final Version, Charged primitives, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
theorem enumerate_spec {m B : ℕ} (f : Fin m → TimeM ℕ α) (h : ∀ i, (f i).time ≤ B) :
    (∀ i, (enumerate f).ret.get i = (f i).ret) ∧ (enumerate f).time ≤ m*B := by
  refine ⟨by simp [enumerate],?_⟩
  simpa [enumerate] using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

end PcpForPpad.Charged
