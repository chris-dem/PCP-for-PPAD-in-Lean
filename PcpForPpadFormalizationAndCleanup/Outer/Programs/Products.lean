import PcpForPpadFormalizationAndCleanup.Outer.Programs.Rows

namespace PcpForPpad.Outer.Program
open scoped Classical
open Finset Polynomial Walk
variable {K H G : Type} [Field K] {n : ℕ} {ζ : K}

/-- Auxiliary. -/
def samples (n : ℕ) (ζ : K) (p : K[X]) :=
  (Op.fft n ζ).run (fun i => p.coeff (val i))

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem samples_eval (h : IsPrimitiveRoot ζ (2^n)) (p : K[X])
    (hp : p.natDegree < 2^n) (x : Address n) :
    samples n ζ p x = p.eval (ζ^val x) := by
  rw [samples,Op.fft_run _ _ h.pow_eq_one,dft,eval_eq_sum_range' hp,← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv digit
  intro i
  rw [mul_comm,pow_mul]
  rfl

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem few_roots (h : IsPrimitiveRoot ζ (2^n)) (p : K[X]) (hp : p ≠ 0) :
    let S := {x : Address n | p.eval (ζ^val x) = 0}
    (univ.filter (· ∈ S)).card ≤ p.natDegree := by
  classical
  intro S
  let z (x : Address n) := ζ^val x
  have hi : Function.Injective z := by
    intro x y he
    exact digit.injective (Fin.ext (h.pow_inj (digit x).isLt (digit y).isLt he))
  rw [← card_image_of_injective _ hi]
  apply le_trans _ (card_filter_eval_eq_zero_le (univ.image z) hp)
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨mem_image_of_mem z (mem_univ _),(mem_filter.mp hy).2⟩

/-- Count centers, including all copies over the small group.
Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem product_gap [Fintype G] [Fintype H] [Nonempty H] (e : G ≃ Address n × H)
    (h : IsPrimitiveRoot ζ (2^n)) (p q r : K[X])
    (hp : p.natDegree < 2^n) (hq : q.natDegree < 2^n) (hr : r.natDegree < 2^n)
    (hd : 2 * (p-q*r).natDegree < 2^n) (hne : p ≠ q*r) :
    1/2 < density {k | samples n ζ p (e k).1 ≠
      samples n ζ q (e k).1 * samples n ζ r (e k).1} := by
  classical
  let S := {x : Address n | (p-q*r).eval (ζ^val x) = 0}
  have he : density {k | samples n ζ p (e k).1 ≠
      samples n ζ q (e k).1 * samples n ζ r (e k).1} = density Sᶜ := by
    unfold density
    refine (Fintype.expect_equiv e _ (fun u => hit Sᶜ u.1) ?_).trans ?_
    · intro k
      simp [hit,Set.indicator,S,samples_eval h _ hp,samples_eval h _ hq,samples_eval h _ hr,sub_eq_zero]
    · rw [← univ_product_univ,expect_product]
      simp
  rw [he,density_card]
  have hb : (univ.filter (· ∈ S)).card ≤ (p-q*r).natDegree := few_roots h _ (sub_ne_zero.mpr hne)
  have hc := card_filter_add_card_filter_not (s := univ) (fun x => x ∈ S)
  rw [card_univ] at hc
  have ha : Fintype.card (Address n) = 2^n := by simp [Address]
  rw [div_lt_div_iff₀ (by norm_num) (by positivity),one_mul]
  change _ < ((univ.filter (fun x => x ∉ S)).card : ℝ) * 2
  exact_mod_cast (show Fintype.card (Address n) < (univ.filter (fun x => x ∉ S)).card * 2 by omega)

end PcpForPpad.Outer.Program
