import PcpForPpadFormalizationAndCleanup.Outer.Codes.Generators
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Tensor
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Determinants

namespace PcpForPpad.Outer
open Walk Finset Filter
noncomputable section

variable {G D E : Type} [Group G] [Fintype G] [Fintype D] [Fintype E] {l : ℝ}

/-- Auxiliary. -/
def leftCayley (a : D → G) : Walk G D := fun i => Equiv.mulLeft (a i)

/-- Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem left_contracts [Nonempty D] {a : D → G} (h : (cayley a).Contracts l) :
    (leftCayley a).Contracts l := by
  have e : leftCayley a = (cayley a).back.transport (Equiv.inv G) := by
    funext d
    ext x
    change a d * x = (x⁻¹ * (a d)⁻¹)⁻¹
    simp
  rw [e]
  exact h.back.transport _

/-- Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem relabel [Nonempty D] {a : D → G} (h : (cayley a).Contracts l) (e : E ≃ D) :
    (cayley (a ∘ e)).Contracts l := by
  intro f hf
  have eq : (cayley (a ∘ e)).avg f = (cayley a).avg f :=
    funext fun _ => Fintype.expect_equiv e _ _ fun _ => rfl
  rw [eq]
  exact h f hf

/-- Auxiliary. -/
abbrev BaseLabel (t : ℕ) := Fin t → Bool × Fin 8

/-- Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem balanced [Nonempty D] {a : D → G} (h : (cayley a).Contracts l)
    {s t : ℕ} [NeZero s] (e : Torus s × BaseLabel t ≃ D × (ZMod s × BaseLabel t)) :
      let b := fun i => a (e i).1
      (cayley b).Contracts l ∧ (leftCayley b).Contracts l := by
  let a' := fun i : D × (ZMod s × BaseLabel t) => a i.1
  have h' : (cayley a').Contracts l := by
    intro f hf
    change ‖vec (((cayley a).copies (ZMod s × BaseLabel t)).avg f)‖ ≤ _
    rw [copies_avg]
    exact h f hf
  exact ⟨relabel h' e,left_contracts (relabel h' e)⟩


/-- Auxiliary. -/
abbrev Repetition (s t k n : ℕ) :=
  Torus s × BaseLabel t ≃ Paired (OuterLabel k) n × (ZMod s × BaseLabel t)

/-- Auxiliary. -/
def repeatLabels {r s t k n : ℕ} (e : Repetition s t k n) (m : ℕ) (L : IndexGroup r)
    (i : Torus s × BaseLabel t) := (generators L k n m).ret.2 (e i).1

/-- All degrees are fixed before the input size and the field are chosen.
Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem uniform (bg : BGElementaryGap) (mg : MGGNumericalRadius) :
    ∃ (p : OuterParams) (t s : ℕ) (_ : NeZero s) (k n m : ℕ) (e : Repetition s t k n), p.d₀ = 16^t ∧
      p.agreement = agreementConstant p.d₀ (delta p.l₀) ∧
      ((mgg s).half.power t).Contracts p.l₀ ∧
      Fintype.card (Torus s × BaseLabel t) = p.d₀ * s^2 ∧
      ∀ {r M : ℕ} (L : IndexGroup r) [DecidableEq L.Bit], 2^r ≤ M →
        (generators L k n m).time ≤ walkBudget k n m M ∧
        (cayley (repeatLabels e m L)).Contracts p.spectral ∧
        (leftCayley (repeatLabels e m L)).Contracts p.spectral := by
  obtain ⟨t,ht,u,hu,hb,hd,h⟩ := base_walk mg
  let C := agreementConstant (16^t) (delta u)
  have hc : 0 < C := by unfold C agreementConstant; positivity
  let l := min (1/(8*C)) (delta u/16)
  have hl : 0 < l := by unfold l; positivity
  let p : OuterParams := ⟨16^t,by omega,u,⟨hu,hb⟩,C,hc,l,hl,le_rfl⟩
  obtain ⟨k,n,m,gap⟩ := expansion bg hl
  let _ := pairedFintype (OuterLabel k) n
  let s := Fintype.card (Paired (OuterLabel k) n)
  have hs : NeZero s := ⟨Fintype.card_pos.ne'⟩
  let e : Repetition s t k n := Fintype.equivOfCardEq
    (by simp [Torus,ZMod.card,s,mul_assoc])
  refine ⟨p,t,s,hs,k,n,m,e,rfl,rfl,(h s).1,(h s).2,fun {r M} L _ hM => ?_⟩
  obtain ⟨time,_,_,ha⟩ := gap L hM
  exact ⟨time,balanced ha e⟩

/-- A single padding cutoff works for every group and every slot type.
Paper: `lem:outer-choice`.

[Final Version, Simultaneous checks, p. 27](../../../paper/PCP-for-PPAD-final.pdf#page=27) -/
theorem field_cutoff (d c q : ℕ) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ p : ℕ, 2^r < p →
      8*c*d.choose c + 26*q*(2^r*r^9)*(r^9)^2 < p^4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 27 (by norm_num : (1:ℝ) < 2)).bound
      (by norm_num : (0:ℝ) < 1))
  refine ⟨N+2*26*q+2*8*c*d.choose c+1,fun r hr p hp => ?_⟩
  have hn := hN r (by omega)
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)^27),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^r),one_mul] at hn
  have he : r^27 ≤ 2^r := by exact_mod_cast hn
  have hm := Nat.lt_two_pow_self (n := r)
  have hi := Nat.le_self_pow (by decide : 2 ≠ 0) (2^r)
  have bound := degree_budget (d := d) (c := c) (q := q) rfl he (by omega) (by omega) (by omega)
  rw [mul_comm 3,pow_mul] at bound
  apply lt_of_le_of_lt (le_of_eq (by ring : 8*c*d.choose c + 26*q*(2^r*r^9)*(r^9)^2 =
    26*q*2^r*r^27 + 8*c*d.choose c))
  exact bound.trans_le ((Nat.pow_le_pow_left hp.le 3).trans
    (Nat.pow_le_pow_right (by omega) (by decide)))

end
end PcpForPpad.Outer
