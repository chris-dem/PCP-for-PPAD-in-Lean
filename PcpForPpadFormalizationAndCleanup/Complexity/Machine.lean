import Cslib.Computability.Machines.Turing.SingleTape.Deterministic

namespace PcpForPpad
open Cslib.Turing Relation Turing

/-- Replace the first cell by the result of testing for the delimiter 01.
On empty input write a single rejection bit.
Paper: `lem:machine`.

[Final Version, Delimiter recognition, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
def markDelimiter (s : List Bool) := [false,true].isPrefixOf s :: s.tail

/-- Auxiliary. -/
def delimiterTM : SingleTapeTM Bool where
  State := Option (Bool × Bool)
  q₀ := none
  tr
    | none, b => (⟨b, some .right⟩, some (some (false, b == some false)))
    | some (false, ok), b => (⟨b, some .left⟩, some (some (true, ok && b == some true)))
    | some (true, ok), _ => (⟨some ok, none⟩, none)

/-- Paper: `lem:machine`.

[Final Version, Delimiter recognition, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
theorem delimiter_steps (s : List Bool) :
    delimiterTM.OutputsWithinTime s (markDelimiter s) 3 := by
  let c := delimiterTM.initCfg s
  let c₁ := (delimiterTM.step c).getD c
  let c₂ := (delimiterTM.step c₁).getD c
  have h₁ : delimiterTM.TransitionRelation c c₁ := by rfl
  have h₂ : delimiterTM.TransitionRelation c₁ c₂ := by rfl
  have h₃ : delimiterTM.TransitionRelation c₂ (delimiterTM.haltCfg (markDelimiter s)) := by
    dsimp only [c₂,c₁,c]
    match s with
    | [] => rfl
    | [a] => cases a <;> rfl
    | a :: b :: _ => cases a <;> cases b <;> rfl
  exact ⟨3, le_rfl, ((RelatesInSteps.single h₁).trans
    (RelatesInSteps.single h₂)).trans (RelatesInSteps.single h₃)⟩

/-- Paper: `lem:machine`.

[Final Version, Delimiter recognition, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
noncomputable def delimiterComputer : SingleTapeTM.PolyTimeComputable markDelimiter where
  tm := delimiterTM
  timeBound _ := 3
  outputsFunInTime := delimiter_steps
  poly := Polynomial.C 3
  bounds _ := by simp

/-- Paper: `lem:machine`.

[Final Version, Delimiter recognition, p. 12](../../paper/PCP-for-PPAD-final.pdf#page=12) -/
noncomputable def afterDelimiter {f : List Bool → List Bool}
    (m : SingleTapeTM.PolyTimeComputable f) : SingleTapeTM.PolyTimeComputable (f ∘ markDelimiter) :=
  delimiterComputer.comp m

end PcpForPpad
