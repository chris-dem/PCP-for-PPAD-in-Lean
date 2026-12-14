import PcpForPpadFormalizationAndCleanup.Geometry.Accuracy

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

variable {m n L b : ℕ} {η ε C ξ : ℝ} {Ω : Type} [Fintype Ω] {D : Dictionary g E τ}
  {P : Law Ω} {T : Ω → Trial ι m L}

lemma risk_mono (P : Law Ω) {A B : Ω → Prop} (h : ∀ r, A r → B r) : risk P A ≤ risk P B := by
  classical
  unfold risk Law.moment
  apply sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast P.nonneg r)
  by_cases ha : A r
  · simp [ha,h r ha]
  · simp [ha]; split <;> norm_num

/-- Auxiliary. All ten underlying drawings are fixed before any trial. -/
def target (D : Dictionary g E τ) (x : Base ι) (ξ a : ℝ) (j : Index n) :=
  piece E a (slots (D.words x ξ) j.1) (grid j.2)

/-- Oracle promises for a fixed input, threshold and offset. One joint
law includes the output index. Every call is measured before selection.
Paper: `def:access`.

[Final Version, Local access model, p. 22](../../paper/PCP-for-PPAD-final.pdf#page=22) -/
structure Access (D : Dictionary g E τ) (x : Base ι) (ξ a η ε C : ℝ) (n : ℕ)
    (P : Law Ω) (T : Ω → Trial ι m L) : Prop where
  uniform : ∀ i, risk P (fun r => (T r).index = i) = 1 / Fintype.card (Fin 4 × ι)
  matching : density P (fun r => (T r).index.2) C
  validation : ∀ j, risk P (fun r => ¬ D.validates x ξ (T r).table.flags j) ≤ allowance τ ε / 3
  flags : risk P (fun r => ¬ D.incidents x ξ (T r).table.flags) ≤ allowance τ ε / 3
  scalars : ∀ j l, risk P (fun r =>
    η/100 < |((T r).table.row j).value l - x (l,(T r).site j)|) ≤ allowance τ ε / (((m:ℝ)+1)*11)
  words : ∀ j l, possible D x ξ l → ∃ read,
    BitAccuracy P C (allowance τ ε / (((m:ℝ)+1)*11)) (E (D.words x ξ l)) read ∧
    ∀ r, ((T r).table.row j).bits l = read (fun r => (T r).site j) r
  mean : Statistics P C (η/2) (allowance τ ε / (10*((n:ℝ)+1)+1))
    (fun j r => (T r).addr j) (block x 3)
  distances : ∀ j : Index n, Statistics P C (η/2) (allowance τ ε / (10*((n:ℝ)+1)+1))
    (fun l r => (T r).addr l) (cost x (target D x ξ a j))

lemma Access.charges (A : Access D x ξ a η ε C n P T) (c : Call m n) :
    risk P (fun r => ¬ (T r).good D x ξ a η c) ≤ budget τ ε m n c := by
  rcases c with (_ | j) | ⟨j,l | l⟩ | (_ | j)
  · exact A.flags
  · exact A.validation j
  · exact (risk_mono P (fun _ h => lt_of_not_ge h)).trans (A.scalars j l)
  · by_cases h : possible D x ξ l
    · obtain ⟨read,ha,hr⟩ := A.words j l h
      have hd : density P (fun r => (T r).site j) C := by
        cases j with
        | none => exact A.matching
        | some i => exact A.mean.2.1 i
      apply le_trans _ (ha _ hd)
      apply risk_mono
      intro r hbad eq
      exact hbad (fun _ => (hr r).trans eq)
    · have h' : (fun r => ¬ (T r).good D x ξ a η (.inr (.inl (j,.inr l)) : Call m n)) =
          fun _ => False := by ext r; simp [Trial.good,h]
      rw [h']
      simp [risk,Law.moment,budget,allowance]
      positivity
  · exact (risk_mono P (fun _ h => lt_of_not_ge h)).trans A.mean.2.2
  · have K := (A.distances j).2.2
    rw [mean_cost] at K
    exact (risk_mono P (fun _ h => lt_of_not_ge h)).trans K

/-- Paper: `lem:geo-procedures`.

[Final Version, Geometric procedures, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem procedures [Nonempty ι] (h : Regular g) (hs : Separated g E d)
    (H : Scales d a τ) (hε : 0 < ε) :
    ∃ η n b, tuned d a τ ε η n b ∧
      ∀ {Ω : Type} [Fintype Ω] {m L : ℕ} (P : Law Ω) (T : Ω → Trial ι m L)
        (D : Dictionary g E τ) (x : Base ι) (ξ C : ℝ), 0 < L →
        ξ ∈ Set.Icc (2/5:ℝ) (3/5) → inCube x →
        FarFromEndpoints g.endpoint (endpoint g E a) τ x →
        Access D x ξ a η ε C n P T →
        4 * P.moment (fun r => |(T r).error g E x a τ n b|^2) ≤ ε^2 := by
  obtain ⟨η,n,b,hp⟩ := tune H hε
  refine ⟨η,n,b,hp,?_⟩
  intro Ω _ m L P T D x ξ C hL hξ hx hf A
  let _ : NeZero m := ⟨A.mean.1.ne'⟩
  exact average_accuracy h hs H hx hf D hξ hL hp P T A.charges

/-- Auxiliary. Flags, all seven bit roles and unary scalar codes. -/
abbrev Wire (m L : ℕ) :=
  Fin 5 ⊕ Option (Fin m) × (Fin 7 ⊕ Fin 4 × Fin (L+1))

/-- Auxiliary. -/
def Table.bit (T : Table m L) : Wire m L → Bool
  | .inl j => ![T.flags.accepts false,T.flags.accepts true,T.flags.next₀,
      T.flags.prev₀,T.flags.prev₁] j
  | .inr (j,.inl l) => (T.row j).bits l
  | .inr (j,.inr (l,v)) => decide ((T.row j).code l = v)

lemma table_injective : Function.Injective (Table.bit (m := m) (L := L)) := by
  intro T U h
  have H (v) := congrFun h v
  have f : T.flags = U.flags := by
    have e : T.flags.accepts = U.flags.accepts := funext fun j => by
      cases j
      · exact H (.inl 0)
      · exact H (.inl 1)
    exact Flags.mk.injEq .. |>.mpr ⟨e,H (.inl 2),H (.inl 3),H (.inl 4)⟩
  have r : T.row = U.row := by
    funext j
    have c : (T.row j).code = (U.row j).code := by
      funext l
      have := H (.inr (j,.inr (l,(U.row j).code l)))
      simpa [Table.bit] using this
    exact Row.mk.injEq .. |>.mpr ⟨c,funext (fun l => H (.inr (j,.inl l)))⟩
  exact Table.mk.injEq .. |>.mpr ⟨f,r⟩

/-- Finite lookup, independent of the graph and block length.
Paper: `lem:loads`.

[Final Version, Conditional read counts, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem lookup (a τ : ℝ) (n b m L : ℕ) :
    ∃ f : Fin 4 → (Wire m L → Bool) → ℝ,
      ∀ i (T : Table m L), f i T.bit = T.estimate a τ n b i := by
  classical
  let read (w : Wire m L → Bool) := if h : ∃ T : Table m L, T.bit = w then
    some h.choose else none
  refine ⟨fun i w => ((read w).map fun T => T.estimate a τ n b i).getD 0,?_⟩
  intro i T
  have h : ∃ U : Table m L, U.bit = T.bit := ⟨T,rfl⟩
  have eq : h.choose = T := table_injective h.choose_spec
  simp [read,h,eq]

variable {Q : Type} [Fintype Q] [DecidableEq Q] {depth : ℕ}

/-- Paper: `lem:loads`.

[Final Version, Conditional read counts, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem physical_total (P : Law Ω) (W : Wire m L → Routine Ω Q depth)
    (answer : Q → Bool) {K : ℚ} (h : ∀ w, Physical P (W w).tree K) (q : Q) :
    (∑ w, ∑ i, P.prob (fun r => (W w).tree.query r answer i = some q)) ≤
      ((Fintype.card (Wire m L) : ℚ) * ∑ i : Fin depth, Fintype.card (Word i.val) * K) /
        Fintype.card Q := by
  apply (sum_le_sum (s := (univ : Finset (Wire m L))) (fun w _ =>
    sum_le_sum (s := (univ : Finset (Fin depth))) (fun i _ =>
      physical_bound (h w) answer i q))).trans
  simp only [← mul_div_assoc,← sum_div,sum_const,card_univ,nsmul_eq_mul,le_refl]

end
end Geo
end PcpForPpad
