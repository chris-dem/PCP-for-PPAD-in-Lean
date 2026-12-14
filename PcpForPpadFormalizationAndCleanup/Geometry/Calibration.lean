import PcpForPpadFormalizationAndCleanup.Geometry.Mesh

namespace PcpForPpad
namespace Geo
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι]
variable {k : ℕ} {g : PathData k} {E : Word k → ι → Bool} {d : ℝ}
open Kind
open Leg

variable {a τ : ℝ}

/-- A fixed grid can serve all scalar positions.
Paper: `lem:calibration`.

[Final Version, Reference and scalar precision, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
theorem scalar_grid {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, 0 < L ∧ ∀ x ∈ Set.Icc (-1:ℝ) 2,
      ∃ i : Fin (L+1), |3*grid i-1-x| ≤ η/100 := by
  obtain ⟨L,hL⟩ := exists_nat_gt (150/η)
  have hp : (0:ℝ) < L := lt_trans (by positivity) hL
  have hn : 0 < L := by exact_mod_cast hp
  refine ⟨L,hn,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := grid_close hn (t := (x+1)/3) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨i,?_⟩
  rw [show 3*grid i-1-x = 3*(grid i-(x+1)/3) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  apply (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 3)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ hη).mp hL]

variable [Nonempty ι]

/-- Paper: `lem:calibration`.

[Final Version, Reference and scalar precision, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
theorem seed_complete (H : Scales d a τ) {f : ι → ℝ} {w : ι → Bool} {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (2/5:ℝ) (3/5)) (hf : ms (f - bits w) ≤ (5*τ)^2) :
    relDist (fun j => decide (ξ ≤ f j)) w < d^2/3 := by
  have h : 100*τ < d := by linarith [H.gap,H.small.2,H.trim,H.radius]
  have hs : (100*τ)^2 < d^2 := by
    exact sq_lt_sq' (by linarith [H.pos,H.radius]) h
  linarith [seed_error f w hξ,sq_nonneg τ,H.radius]

/-- Fixed reference semantics, with no computational claim about finding the name.
Paper: `lem:calibration`.

[Final Version, Reference and scalar precision, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
theorem dictionary_exists (hs : Separated g E d) (H : Scales d a τ) :
    Nonempty (Dictionary g E τ) := by
  classical
  let near (y : ι → Bool) (u : Word k) := g.valid u ∧ relDist y (E u) < d^2/3
  let ref (y : ι → Bool) := if h : ∃ u, near y u then some h.choose else none
  refine ⟨⟨ref,?_,?_⟩⟩
  · intro y u h
    unfold ref at h
    split at h
    · rename_i h'
      exact (Option.some.inj h) ▸ h'.choose_spec.1
    · contradiction
  · intro f ξ hξ u hu hf
    let y := fun j => decide (ξ ≤ f j)
    have h₀ : relDist y (E u) < d^2/3 := seed_complete H hξ hf
    have hex : ∃ v, near y v := ⟨u,hu,h₀⟩
    change ref y = some u
    simp only [ref,hex,dite_true]
    congr 1
    by_contra hn
    obtain ⟨hv,hr⟩ := hex.choose_spec
    have hsep := hs.2.2 _ _ hv hu hn
    have ht := (relDist_metric (E hex.choose) y (E u)).2.2.2
    linarith [ht.1,ht.2,sq_nonneg d]

end
end Geo
end PcpForPpad
