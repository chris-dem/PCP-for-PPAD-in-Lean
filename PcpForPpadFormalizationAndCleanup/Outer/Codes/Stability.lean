import PcpForPpadFormalizationAndCleanup.Outer.Codes.Testing

namespace PcpForPpad.Outer
open Walk Finset
open scoped BigOperators
noncomputable section

namespace Repair
variable {V D : Type} [Fintype V] [Fintype D] [Nonempty V] [Nonempty D]
  (r : Equiv.Perm Part) (P : Part → Walk V D) {l : ℝ}

/-- Auxiliary. -/
def nbr (s : Part) (v : V) (i : D) : Part × V := (r s,P s i v)

/-- Auxiliary. -/
def mix (p : Part × V → ℝ) (x : Part × V) := 𝔼 i, p (nbr r P x.1 x.2 i)

/-- Paper: `lem:outer-repair`.

[Final Version, Conflict repair, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem part_mixing (h : ∀ s, (P s).Contracts l) (hl : 0 ≤ l)
    (p : Part × V → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (𝔼 x, p x * mix r P p x) ≤ 4*(𝔼 x, p x)^2 + l*(𝔼 x, p x^2) := by
  let f := fun s v => p (s,v)
  let a := fun s => 𝔼 v, f s v
  let b := fun s => 𝔼 v, (f s v)^2
  have ha (s) : 0 ≤ a s := expect_nonneg fun _ _ => hp _
  have bound (s) : a s ≤ 4 * (𝔼 x, p x) := by
    have e : 4 * (𝔼 x, p x) = ∑ j, a j := by
      rw [expect_pair]
      simpa [Part] using Fintype.card_mul_expect a
    rw [e]
    exact single_le_sum (fun j _ => ha j) (mem_univ _)
  have aux (s) : spread (f s) ≤ b s := by
    rw [spread_eq]
    exact sub_le_self _ (sq_nonneg _)
  rw [expect_pair]
  apply le_trans (b := 𝔼 s, (4*(𝔼 x, p x)*a (r s) + l*((b s + b (r s))/2)))
  · apply expect_le_expect
    intro s _
    have hb := (abs_le.mp ((h s).bilinear hl (f s) (f (r s)))).2
    apply (sub_le_iff_le_add'.mp hb).trans
    apply add_le_add (mul_le_mul_of_nonneg_right (bound s) (ha _))
    apply mul_le_mul_of_nonneg_left _ hl
    have hx := spread_pos (f s)
    have hy := spread_pos (f (r s))
    apply Real.sqrt_le_iff.mpr
    have x := aux s
    have y := aux (r s)
    refine ⟨by linarith,?_⟩
    nlinarith [mul_le_mul x y hy (hx.trans x),sq_nonneg (b s - b (r s))]
  · have ea : (𝔼 s, a (r s)) = 𝔼 x, p x :=
      (Fintype.expect_equiv r _ a fun _ => rfl).trans (expect_pair p).symm
    have eb : (𝔼 s, b (r s)) = 𝔼 s, b s := Fintype.expect_equiv r _ b fun _ => rfl
    have ec : (𝔼 s, b s) = 𝔼 x, p x^2 := (expect_pair (fun x => p x^2)).symm
    rw [expect_add_distrib,← mul_expect,← mul_expect,← expect_div,expect_add_distrib,ea,eb,ec]
    exact le_of_eq (by ring)

/-- After the degree is fixed, discreteness gives a second-moment lower
bound directly. No summation over the slot types is needed.
Paper: `lem:outer-repair`.

[Final Version, Conflict repair, p. 28](../../../paper/PCP-for-PPAD-final.pdf#page=28) -/
theorem stable_zero (s : Equiv.Perm Part) (Q : Part → Walk V D)
    (h : ∀ i, (P i).Contracts l) (h' : ∀ i, (Q i).Contracts l)
    {C : ℝ} (hc : 0 < C) (hl : 0 ≤ l) (hb : l ≤ 1/(8*C))
    (p : Part × V → ℝ) (hp : ∀ x, 0 ≤ p x)
    (discrete : ∀ x, p x ≤ Fintype.card D * p x^2)
    (stable : ∀ x, p x ≤ C*(mix r P p x + mix s Q p x))
    (small : 𝔼 x, p x < 1/(16*C*Fintype.card D)) : (𝔼 x, p x) = 0 := by
  let μ := 𝔼 x, p x
  let e := 𝔼 x, p x^2
  have lo : μ ≤ Fintype.card D * e := by
    unfold μ e
    rw [mul_expect]
    exact expect_le_expect fun x _ => discrete x
  have hi : e ≤ C*((𝔼 x, p x * mix r P p x) + (𝔼 x, p x * mix s Q p x)) := by
    rw [← expect_add_distrib,mul_expect]
    apply expect_le_expect
    intro x _
    rw [← mul_add,mul_left_comm,sq]
    exact mul_le_mul_of_nonneg_left (stable _) (hp _)
  have upper := hi.trans (mul_le_mul_of_nonneg_left
    (add_le_add (part_mixing r P h hl p hp) (part_mixing s Q h' hl p hp)) hc.le)
  change e ≤ C*(4*μ^2+l*e+(4*μ^2+l*e)) at upper
  have he : 0 ≤ e := expect_nonneg fun _ _ => sq_nonneg _
  have hcl := (le_div_iff₀ (by positivity)).mp hb
  have main : e ≤ 16*C*μ^2 := by nlinarith [mul_le_mul_of_nonneg_right hcl he]
  have hμ : 0 ≤ μ := expect_nonneg fun _ _ => hp _
  apply le_antisymm _ hμ
  by_contra! hpos
  have b := (lt_div_iff₀ (by positivity)).mp small
  have e' := lo.trans (mul_le_mul_of_nonneg_left main (by positivity))
  change 0 < μ at hpos
  change μ * _ < _ at b
  nlinarith [mul_lt_mul_of_pos_left b hpos]

end Repair
end
end PcpForPpad.Outer
