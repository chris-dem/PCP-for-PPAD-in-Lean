import Mathlib

/-!
# The remainder trick

The outer representation must check that *all* `h` local row equations of a
transcript hold, with a constant rejection gap, and without sampling one row at
random (which would miss a single false row). The paper encodes the rows as the
values `R(ωʲ)`, `0 ≤ j < h`, of one polynomial `R` at the `h`-th roots of unity,
and stores (an encoding of) the remainder `R mod (Zʰ - 1)`. Since `Zʰ - 1` is the
annihilator of the grid `{ωʲ}`, the remainder is the zero polynomial exactly when
every row holds. A single false row makes the remainder nonzero, and a
constant-distance code turns that into a constant fraction of disagreeing symbols.

We verify the algebraic core, `R mod (Xʰ - 1) = 0 ↔ ∀ j < h, R(ζʲ) = 0`, and the
root-counting bound that turns a false polynomial identity into a constant gap.
-/

namespace PcpForPpad

open Polynomial

/-- **Remainder trick.** Over a field with a primitive `h`-th root of unity `ζ`,
the remainder of `R` modulo `Xʰ - 1` vanishes iff `R` vanishes at every `ζʲ`,
`j < h`.

Paper: `lem:remainder`.

[Lemma 8.1 (Remainder trick), p. 43](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=43) -/
theorem modByMonic_X_pow_sub_one_eq_zero_iff {K : Type*} [Field K] {h : ℕ} (hh : 0 < h)
    {ζ : K} (hζ : IsPrimitiveRoot ζ h) (R : K[X]) :
    R %ₘ (X ^ h - 1) = 0 ↔ ∀ j < h, R.eval (ζ ^ j) = 0 := by
  have hmon : (X ^ h - 1 : K[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : K) hh.ne'
  rw [modByMonic_eq_zero_iff_dvd hmon]
  constructor
  · rintro ⟨q, rfl⟩ j _
    rw [eval_mul]
    apply mul_eq_zero_of_left
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  · intro hR
    rw [X_pow_sub_one_eq_prod hh hζ]
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit
    · intro a ha
      have : NeZero h := ⟨hh.ne'⟩
      rw [Polynomial.mem_nthRootsFinset hh] at ha
      obtain ⟨j, hj, rfl⟩ := hζ.eq_pow_of_pow_eq_one ha
      exact dvd_iff_isRoot.2 (hR j hj)

/-- **Root counting (the distance behind the gap).** A nonzero polynomial of degree
`D` vanishes on at most `D` points of any finite set. The paper applies this to a
false identity of degree `< M_o / 2` on `M_o` evaluation points, which then fails on
more than half of them.

Paper: `lem:remainder`.

[Lemma 8.1 (Remainder trick), p. 43](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=43) -/
theorem card_filter_eval_eq_zero_le {K : Type*} [Field K] [DecidableEq K]
    (s : Finset K) {p : K[X]} (hp : p ≠ 0) :
    (s.filter fun x => p.eval x = 0).card ≤ p.natDegree := by
  calc (s.filter fun x => p.eval x = 0).card ≤ p.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, mem_roots hp]
        exact hx.2
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p

end PcpForPpad
