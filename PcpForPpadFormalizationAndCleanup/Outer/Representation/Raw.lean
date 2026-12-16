import PcpForPpadFormalizationAndCleanup.Outer.Codes.Budgets
import PcpForPpadFormalizationAndCleanup.Foundations.Hamming

namespace PcpForPpad.Outer.Evolution
open Walk Finset Cslib.Algorithms.Lean
noncomputable section

/-- A full tuple read in the order of its A rows, plus the repeated clock.
Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
structure Raw (G D U K : Type) (k c s m n : ℕ) [Field K] where
  sites : G ≃ Fin (s+1)
  letters : ((Part → D → U → K) × Word c) ≃ Fin m
  rows : Word (k+c) → Packed G D (U → K)
  address : Fin k → G × D × U
  moves : Walk G D
  twist : D → Equiv.Perm (U → K)
  checks : Bool → LocalCode D K
  labels : Fin n ≃ D

namespace Raw
variable {G D U K : Type} {k c s m n : ℕ} [Field K] (R : Raw G D U K k c s m n)
  (pad : ℕ)

/-- Auxiliary. -/
def control (v : Word (k+c)) : Word c := fun j => v (Fin.natAdd k j)

/-- Auxiliary. -/
def letter {X : Type} (e : X ≃ Fin m) (pad : ℕ) (x : X) : Word (bitBound m+pad) :=
  fun i => (wire e pad x)[i.val]'(by rw [wire_length]; exact i.isLt)

/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem letter_round {X : Type} (e : X ≃ Fin m) (x : X) :
    Outer.unpack e pad (List.ofFn (letter e pad x)) = some x := by
  apply (unpack_iff ..).mpr
  apply List.ext_getElem
  · simp [wire_length]
  · intro j h h'
    simp [letter]

/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
def encode (v : Word (k+c)) (i : Fin (s+1)) : Word (bitBound m+pad) :=
  letter R.letters pad (R.rows v (R.sites.symm i),control v)

/-- Auxiliary. -/
def receive (z : Fin (s+1) → Word (bitBound m+pad)) (a : G) : Symbol D U (Fin c) K :=
  Outer.unpack R.letters pad (List.ofFn (z (R.sites a)))

/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem noisy (v : Word (k+c)) (z : Fin (s+1) → Word (bitBound m+pad)) [Fintype G] :
    ∃ S : Set G, density S = relDist z (R.encode pad v) ∧
      agrees S (R.receive pad z) (canonical (R.rows v) (control v)) := by
  let T := {i | z i ≠ R.encode pad v i}
  refine ⟨R.sites ⁻¹' T,?_,?_⟩
  · have he : density (R.sites ⁻¹' T) = density T := by
      apply Fintype.expect_equiv R.sites
      intro i
      simp [hit,Set.indicator]
    rw [he,density_card]
    rfl
  · intro a ha
    have he : z (R.sites a) = R.encode pad v (R.sites a) := not_ne_iff.mp ha
    simp [receive,he,encode,letter_round,canonical]

variable [DecidableEq K] [Fintype G] [Fintype D] [Fintype U]

/-- Auxiliary. -/
def extract (x : G → Symbol D U (Fin c) K) : Word (k+c) :=
  Fin.append (fun i : Fin k =>
    let a := R.address i
    decide ((parse (x a.1)).1 0 a.2.1 a.2.2 = 1))
    (parse (x (R.sites.symm 0))).2

/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
def Systematic := ∀ v i, let a := R.address i
  R.rows v a.1 0 a.2.1 a.2.2 = if v (Fin.castAdd c i) then 1 else 0

omit [Fintype G] [Fintype D] [Fintype U] in
/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem read_back (h : R.Systematic) (v : Word (k+c)) :
    R.extract (canonical (R.rows v) (control v)) = v := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    have he := h v i
    dsimp only at he
    simp [extract,parse,canonical,he]
  | right j => simp [extract,parse,canonical,control]

/-- Auxiliary. -/
def cost (B : ℕ) :=
  let r := max (R.checks false).checks.length (R.checks true).checks.length
  (Fintype.card G+2) * (Fintype.card G * localCharge n B r (Fintype.card U) c) +
    (Fintype.card G+k+c+1) * (bitBound m+pad+B+1)^2

/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
def decode (B t : ℕ) (z : Fin (s+1) → Word (bitBound m+pad)) : TimeM ℕ (Word (k+c)) :=
  let run := runCorrection R.moves R.twist R.checks R.labels B t (R.receive pad z)
  ⟨R.extract run.ret,run.time + (Fintype.card G+k+c+1) * (bitBound m+pad+B+1)^2⟩


/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem decode_cost (B t : ℕ) (z : Fin (s+1) → Word (bitBound m+pad)) :
    (R.decode pad B t z).time ≤ R.cost pad B := by
  let r := max (R.checks false).checks.length (R.checks true).checks.length
  have ht := correction_cost (correct R.twist R.checks R.labels B t) R.moves
    (localCharge n B r (Fintype.card U) (Fintype.card (Fin c))) (rounds G) (R.receive pad z)
  have hr : rounds G ≤ Fintype.card G+2 := by
    unfold rounds
    apply Nat.add_le_add_right
    exact (Nat.clog_mono_right 2 (Nat.le_add_right _ 2)).trans (bitBound_linear _)
  apply Nat.add_le_add_right
  exact ht.2.trans (Nat.mul_le_mul hr (by rw [Fintype.card_fin]))

variable [Nonempty G] [Nonempty D] {l δ : ℝ}

/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
structure Laws (l δ : ℝ) : Prop where
  systematic : R.Systematic
  exact : ∀ v, (checkedAxis R.moves R.twist R.checks).Exact (R.rows v)
  contraction : R.moves.Contracts l
  separated : ∀ b, Separated (R.checks b).valid δ
  nonneg : 0 ≤ l
  gap : l ≤ δ/16
  pos : 0 < δ
  upper : δ ≤ 1

/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem decode_exact (h : R.Laws l δ) (B : ℕ) (v : Word (k+c))
    (z : Fin (s+1) → Word (bitBound m+pad)) (hz : relDist z (R.encode pad v) < δ/4) :
    (R.decode pad B ⌈δ/2 * Fintype.card D⌉₊ z).ret = v := by
  obtain ⟨S,hs,ha⟩ := R.noisy pad v z
  have hr := run_spec R.moves R.twist R.checks R.labels B h.pos h.upper h.separated
    h.contraction h.nonneg h.gap (h.exact v) (control v) S (hs.trans_lt hz) _ ha
  exact (congrArg R.extract hr.1).trans (R.read_back h.systematic v)

/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem distance (h : R.Laws l δ) {v w : Word (k+c)} (hne : v ≠ w) :
    δ/4 ≤ relDist (R.encode pad v) (R.encode pad w) := by
  by_contra! hi
  have hv := R.decode_exact pad h 1 v (R.encode pad v) (by
    rw [(relDist_metric _ _ (R.encode pad v)).2.2.1.mpr rfl]; linarith [h.pos])
  exact hne (hv.symm.trans (R.decode_exact pad h 1 w _ hi))

end Raw
end
end PcpForPpad.Outer.Evolution
