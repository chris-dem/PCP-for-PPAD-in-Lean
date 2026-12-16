import PcpForPpadFormalizationAndCleanup.Outer.Programs.Selectors

namespace PcpForPpad.Outer.Program
open Finset
noncomputable section

variable {H I X Y : Type} [Group H] [Fintype I] [DecidableEq I] [Fintype H]
  (ρ : H →* Equiv.Perm I) (K : Type) [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {n : ℕ} (e : Fin n ≃ I) (f : Gamma ρ → X)
  (E : (Gamma ρ → X) →ₗ[K] (Gamma ρ → Y))

/-- Auxiliary. -/
def target (t : ℕ) := E (cutoff ρ K f (initial e t))

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem ends (h : (2:K) ≠ 0) (hb : (Fintype.card H : K) ≠ 0) :
    target ρ K e f E 0 = 0 ∧ target ρ K e f E (2^n) = E f := by
  have he : initial e (2^n) = univ := by
    ext v
    simpa [initial] using (show rankAt e v < 2^n from ((number e) v).isLt)
  unfold target
  rw [he,cutoff_all ρ K f h hb]
  simp [initial,cutoff]

/-- At the pivot these are the focus slots read at one center.
Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
def gather (ν : Bits I) (k : Gamma ρ) (a u : H) :=
  let v := shift ρ a ν
  let l := k * pureH ρ (k.right⁻¹*u)
  walsh K v (coords ρ l).1 • pinpoint ρ K e (rankAt e v) f l

/-- Restrict the input to the orbit synthesis and evaluate at one center.
Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
def pivotMap (ν : Bits I) (k : Gamma ρ) : (H → H → X) →ₗ[K] Y :=
  (Fintype.card H : K)⁻¹ • (LinearMap.proj k).comp (E.comp (synthesis ρ K ν))

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem reversible (h : (2:K) ≠ 0) (j : Fin (2^n)) (k : Gamma ρ) :
    let v := (number e).symm j
    let d := pivotMap ρ K E v k (gather ρ K e f v k)
    target ρ K e f E j.val k + d = target ρ K e f E (j.val+1) k ∧
    target ρ K e f E (j.val+1) k - d = target ρ K e f E j.val k := by
  intro v d
  have hg (a u : H) : gather ρ K e f v k a u = coeff ρ K (shift ρ a v) f u := by
    unfold gather
    simp only [single_mode ρ K _ f e h]
    exact focus ρ K _ f k u
  have hd : d = E (block ρ K v f) k := by
    simp only [d,pivotMap,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      block,map_smul,Pi.smul_apply]
    have he : synthesis ρ K v (gather ρ K e f v k) = ∑ a, mode ρ K (shift ρ a v) f := by
      funext l
      simp [synthesis,mode,hg]
    rw [he]
  obtain ⟨he,hn⟩ := initial_succ e j
  unfold target cutoff
  rw [he,sum_insert hn,map_add,Pi.add_apply,hd]
  exact ⟨add_comm ..,add_sub_cancel_left ..⟩

end
end PcpForPpad.Outer.Program
