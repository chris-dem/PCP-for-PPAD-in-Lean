import PcpForPpadFormalizationAndCleanup.Geometry.Schedule
import PcpForPpadFormalizationAndCleanup.Foundations.Probability

namespace PcpForPpad
namespace Geo
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι]
variable {k : ℕ} {g : PathData k} {E : Word k → ι → Bool} {d : ℝ}
open Kind
open Leg
variable {a τ : ℝ} {e f l m : Leg k} {t s : ℝ}
variable {p q : Frame ι} {x y : Base ι}

/-- A fixed reference rule, independent of trials, validation and requested precision.
Paper: `def:access`.

[Final Version, Local access model, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
structure Dictionary (g : PathData k) (E : Word k → ι → Bool) (τ : ℝ) where
  ref : (ι → Bool) → Option (Word k)
  valid : ∀ y u, ref y = some u → g.valid u
  complete : ∀ (f : ι → ℝ) ξ, ξ ∈ Set.Icc (2/5:ℝ) (3/5) →
    ∀ u, g.valid u → ms (f - bits (E u)) ≤ (5*τ)^2 →
      ref (fun j => decide (ξ ≤ f j)) = some u

/-- Auxiliary. -/
def seed (x : Base ι) (ξ : ℝ) (b : Bool) (i : ι) :=
  decide (ξ ≤ block x (if b then 1 else 0) i)

/-- Auxiliary. -/
def names (g : PathData k) (u v : Word k) : Fin 7 → Word k :=
  ![u,(g.next u).getD u,(g.prev v).getD v,v,(g.prev u).getD u,
    g.source,(g.next g.source).getD g.source]

/-- Auxiliary. Two validation bits and three incident flags. -/
structure Flags where
  accepts : Bool → Bool
  next₀ : Bool
  prev₀ : Bool
  prev₁ : Bool

/-- Auxiliary. -/
def Flags.reserve (f : Flags) (w : Fin 7 → Word k) : Reserve k :=
  ⟨w,f.accepts false && f.next₀,f.accepts false && f.next₀ && f.prev₀,f.accepts true && f.prev₁⟩

namespace Dictionary
variable (D : Dictionary g E τ) (x : Base ι) (ξ : ℝ)

/-- Auxiliary. Rejected references use a public dummy name only in the analysis. -/
def vertex (b : Bool) := (D.ref (seed x ξ b)).getD g.source

/-- Auxiliary. -/
def words := names g (D.vertex x ξ false) (D.vertex x ξ true)

/-- Paper: `def:access`.

[Final Version, Local access model, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
def validates (f : Flags) (b : Bool) :=
  (f.accepts b → (D.ref (seed x ξ b)).isSome) ∧
  ∀ u, g.valid u → visible x (if b then 1 else 0) (E u) τ → f.accepts b

/-- Paper: `def:access`.

[Final Version, Local access model, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
def incidents (f : Flags) :=
  (f.accepts false → f.next₀ = (g.next (D.vertex x ξ false)).isSome ∧
    f.prev₀ = (g.prev (D.vertex x ξ false)).isSome) ∧
  (f.accepts true → f.prev₁ = (g.prev (D.vertex x ξ true)).isSome)

lemma vertex_valid (h : Regular g) (b : Bool) : g.valid (D.vertex x ξ b) := by
  unfold vertex
  cases eq : D.ref (seed x ξ b) with
  | none => exact h.1.source_valid
  | some v => exact D.valid _ v eq

lemma close (hξ : ξ ∈ Set.Icc (2/5:ℝ) (3/5)) (b : Bool) (u : Word k) (hu : g.valid u)
    (hv : visible x (if b then 1 else 0) (E u) τ) : D.vertex x ξ b = u := by
  unfold vertex seed
  rw [D.complete _ ξ hξ u hu hv]
  rfl

/-- Paper: `lem:coverage`.

[Final Version, Two-seed coverage, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
theorem reserve_ok (h : Regular g) (hξ : ξ ∈ Set.Icc (2/5:ℝ) (3/5))
    (f : Flags) (hv : ∀ b, D.validates x ξ f b) (hi : D.incidents x ξ f) :
    (f.reserve (D.words x ξ)).ok g E x τ := by
  have next (u) (hu : g.valid u) (hn : (g.next u).isSome) :
      edge g u ((g.next u).getD u) := by
    obtain ⟨v,hv⟩ := next_edge h hu (Option.isSome_iff_ne_none.mp hn)
    simpa [hv.2.2.1] using hv
  have prev (u) (hu : g.valid u) (hn : (g.prev u).isSome) :
      edge g ((g.prev u).getD u) u := by
    obtain ⟨v,hv⟩ := prev_edge h hu (Option.isSome_iff_ne_none.mp hn)
    simpa [hv.2.2.2.1] using hv
  simp only [Reserve.ok,Flags.reserve,words,names,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val, Bool.and_eq_true]
  refine ⟨trivial,next _ h.1.source_valid h.1.outgoing,?_,?_,?_,?_,?_⟩
  · rintro ⟨ha,hb⟩
    exact next _ (D.vertex_valid x ξ h false) ((hi.1 ha).1.symm.trans hb)
  · rintro ⟨ha,hb⟩
    exact prev _ (D.vertex_valid x ξ h true) ((hi.2 ha).symm.trans hb)
  · rintro ⟨ha,hb⟩
    exact ⟨ha,prev _ (D.vertex_valid x ξ h false) ((hi.1 ha.1).2.symm.trans hb)⟩
  · intro u v he hz
    have hu := D.close x ξ hξ false u he.1 hz
    have ha := (hv false).2 u he.1 hz
    obtain ⟨hn,hp⟩ := hi.1 ha
    rw [hu,he.2.2.1] at hn
    simp [ha,hu,hn,he.2.2.1]
    intro w hw
    simp [hu,hw.2.2.2.1] at hp ⊢
    exact hp
  · intro u v he hz
    have hu := D.close x ξ hξ true v he.2.1 hz
    have ha := (hv true).2 v he.2.1 hz
    have hp := hi.2 ha
    simp [ha,hu,he.2.2.2.1] at hp ⊢
    exact hp

end Dictionary

variable {Ω Q : Type} [Fintype Ω] {depth : ℕ}

/-- Auxiliary. Unconditional risk on the joint coordinate and trial tape. -/
def risk (L : Law Ω) (bad : Ω → Prop) : ℝ := by
  classical
  exact L.moment fun r => if bad r then (1:ℝ) else 0

/-- Paper: `def:access`.

[Final Version, Local access model, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
def density (L : Law Ω) (address : Ω → ι) (C : ℝ) :=
  ∀ j, (Fintype.card ι : ℝ) * risk L (fun r => address r = j) ≤ C

/-- A bounded Boolean call with a total output even on a short or impossible path.
Paper: `def:access`.

[Final Version, Local access model, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
structure Routine (Ω Q : Type) (depth : ℕ) where
  tree : AnswerTree Ω Q depth
  result : Ω → Option (Word depth) → Bool

/-- Auxiliary. -/
def Routine.run (R : Routine Ω Q depth) (r : Ω) (answer : Q → Bool) :=
  R.result r (R.tree.history r answer depth le_rfl)

/-- Paper: `def:access`.

[Final Version, Local access model, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
def BitAccuracy (L : Law Ω) (C ε : ℝ) (v : ι → Bool)
    (read : (Ω → ι) → Ω → Bool) :=
  ∀ j, density L j C → risk L (fun r => read j r ≠ v (j r)) ≤ ε

/-- Paper: `def:access`.

[Final Version, Local access model, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
def Statistics (L : Law Ω) (C ε δ : ℝ) {n : ℕ} (addr : Fin n → Ω → ι)
    (f : ι → ℝ) :=
  0 < n ∧ (∀ j, density L (addr j) C) ∧
  risk L (fun r => ε < |(𝔼 j, f (addr j r)) - 𝔼 i, f i|) ≤ δ

/-- Separate optional bound on the unfolded physical tree, including wrong branches.
The address table is shared by every offset.
Paper: `def:access`.

[Final Version, Local access model, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
def Physical [Fintype Q] [DecidableEq Q] (L : Law Ω) (T : AnswerTree Ω Q depth) (C : ℚ) :=
  ∀ i a q, (T.hypothetical L i a).mass (some q) ≤ C / Fintype.card Q

/-- Paper: `lem:loads`.

[Final Version, Conditional read counts, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem physical_bound [Fintype Q] [DecidableEq Q] {L : Law Ω} {T : AnswerTree Ω Q depth}
    {C : ℚ} (h : Physical L T C) (answer : Q → Bool) (i : Fin depth) (q : Q) :
    L.prob (fun r => T.query r answer i = some q) ≤
      (Fintype.card (Word i.val) : ℚ) * (C / Fintype.card Q) := by
  apply (T.query_bound L answer i q).trans
  simpa using sum_le_sum (s := (univ : Finset (Word i.val))) (fun a _ => h i a q)

end
end Geo
end PcpForPpad
