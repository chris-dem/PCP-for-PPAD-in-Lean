import PcpForPpadFormalizationAndCleanup.Outer.Programs.Modulation

namespace PcpForPpad.Outer.Program
open Walk
noncomputable section

variable {I H V D : Type} [Group H] [Fintype I] [Fintype H] [DecidableEq H]
  (ρ : H →* Equiv.Perm I) (K : Type) [Field K]
  (freq : Fin 3 → Bits I) (g : V × D → Gamma ρ) (b : Fin 3)

local notation "E" => (V × D)
local notation "G" => Gamma ρ
local notation "M" => (H × H)
local notation "A" => leftCayley g
local notation "B" => cayley g
local notation "T" => matrixTwist ρ K freq g b
local notation "IdK" => (fun _ : V × D => LinearEquiv.refl K (Unit → K))

/-- Auxiliary. -/
def signErrors (x y : Line G E Unit K) (u v w z : Line G E M K) :=
  failed (fun s i k => inflate ρ K (freq b) k (x s i k)) u ∪
  failed v w ∪ failed (fun s i k => collapse K H (z s i k)) y

/-- The two pairs of matrix lines stand for the two axes of their
respective full words. Each pair has one payload. The comparison of the
middle lines changes the left twist without using a left-axis distance claim.
Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem sign_compare [Fintype V] [Fintype D] [Nonempty V] [Nonempty D] [DecidableEq I]
    (C : Bool → Bool → LocalCode E K) (J : Set E) (hj : J.Nonempty)
    {l δ : ℝ} (hp : (cayley g).Contracts l) (hl : 0 ≤ l)
    (hd : ∀ a s, Separated (C a s).valid δ)
    {x y : Line G E Unit K} {u v w z : Line G E M K}
    {f out : G → Unit → K} {p q : G → M → K}
    (hx : Certifies A IdK (C true) J x f)
    (hu : Certifies A (T true false true) (C true) J u p)
    (hv : Certifies B (T true false false) (C false) J v p)
    (hw : Certifies B (T false false false) (C false) J w q)
    (hz : Certifies A (T false false true) (C true) J z q)
    (hy : Certifies A IdK (C true) J y out)
    (ht : density (signErrors ρ K freq b x y u v w z) < (δ-l)/4) :
    p = (fun k => inflate ρ K (freq b) k (f k)) ∧ q = p ∧
    out = (fun k => walsh K (freq b) (coords ρ k).1 • f k) := by
  obtain ⟨ha,hb⟩ := lift_scalar ρ K freq g b (C true) J hx
  have ep : (fun k => inflate ρ K (freq b) k (f k)) = p := by
    by_contra hn
    exact ht.not_ge ((ha.gap hu (left_contracts hp) hl (hd true) hj hn).trans
      (density_mono fun _ h => .inl (.inl h)))
  rw [hb] at hv
  have eq : p = q := by
    by_contra hn
    exact ht.not_ge ((hv.gap hw hp hl (hd false) hj hn).trans
      (density_mono fun _ h => .inl (.inr h)))
  rw [← eq,← ep] at hz
  have hc := contract_scalar ρ K freq g b (C true) J f hz
  refine ⟨ep.symm,eq.symm,?_⟩
  by_contra hn
  exact ht.not_ge ((hc.gap hy (left_contracts hp) hl (hd true) hj (Ne.symm hn)).trans
    (density_mono fun _ h => .inr h))

end
end PcpForPpad.Outer.Program
