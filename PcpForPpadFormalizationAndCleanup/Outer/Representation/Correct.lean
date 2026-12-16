import PcpForPpadFormalizationAndCleanup.Outer.Representation.Raw

namespace PcpForPpad.Outer.Evolution.Raw
open Walk
noncomputable section

variable {G D U K : Type} {k c s m n : ℕ} [Field K] [DecidableEq K]
  [Fintype D] [Fintype U] (R : Raw G D U K k c s m n) (pad B : ℕ)

/-- Deserialize every input port, using the correcting rule's erasure branch
for noncanonical padding. Always output a canonically padded word.
Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
def localStep (t : ℕ) (u : Bool × D → Word (bitBound m+pad)) :=
  letter R.letters pad (parse (correct R.twist R.checks R.labels B t
    (fun i => Outer.unpack R.letters pad (List.ofFn (u i)))))

variable [Nonempty D] [Fintype G] {δ l : ℝ}

/-- Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem local_sound (h : R.Laws l δ) (v : Word (k+c)) :
    confines R.moves (R.localStep pad B ⌈δ/2 * Fintype.card D⌉₊) δ
      (R.encode pad v ∘ R.sites) := by
  intro S x hx g hg
  let z := fun a => Outer.unpack R.letters pad (List.ofFn (x a))
  have hz : agrees S z (canonical (R.rows v) (control v)) := by
    intro a ha
    simp [z,hx a ha,encode,letter_round,canonical]
  have he := correction_confines R.moves R.twist R.checks R.labels B h.upper h.separated
    (h.exact v) (control v) S z hz g hg
  have hw := congrArg (fun y => letter R.letters pad (parse y)) he
  simpa only [Function.comp_apply,encode,Equiv.symm_apply_apply,step,localStep,z,canonical,
    parse,Option.getD_some] using! hw

/-- The output bad set is chosen before any of the values on the input bad set.
Paper: `lem:raw-recovery`.

[Final Version, Raw recovery, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem local_rounds [Nonempty G] (h : R.Laws l δ) (S : Set G) (hs : density S ≤ δ/8)
    (t : ℕ) :
    ∃ T : Set G, density T ≤ density S/2^t ∧
      ∀ v x, agrees S x (R.encode pad v ∘ R.sites) →
      agrees T ((step R.moves (R.localStep pad B ⌈δ/2 * Fintype.card D⌉₊))^[t] x)
        (R.encode pad v ∘ R.sites) := by
  refine ⟨(nextSet R.moves δ)^[t] S,
    shrink_rounds h.contraction h.pos h.nonneg h.gap S (by linarith [h.pos]) t,?_⟩
  exact fun v x => (R.local_sound pad B h v).iterate S t x

end
end PcpForPpad.Outer.Evolution.Raw
