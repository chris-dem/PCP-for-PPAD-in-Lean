import PcpForPpadFormalizationAndCleanup

open PcpForPpad Cslib.Circuits

example : Parse.complete Parse.nat selfDelim [true,false] = none := by decide
example : Parse.complete Parse.nat selfDelim [false,true] = none := by decide
example : Parse.complete Parse.rat encodeRat (selfDelim 3 ++ selfDelim 0) = none := by decide
example : Parse.complete Parse.generalized GCircuit.encode exSmall.encode = some exSmall :=
  Parse.generalized_read _
example : (Parse.complete Parse.generalized GCircuit.encode (exSmall.encode ++ [false])).isNone :=
  by decide

#print axioms PcpForPpad.Parse.generalized_read
#print axioms PcpForPpad.Parse.instance_read

example : markDelimiter [false,true,false] = [true,true,false] ∧
    markDelimiter [false] = [false] ∧ markDelimiter [] = [false] := by decide

def coin : Law Bool := ⟨fun _ => 1/2, by intros; norm_num, by simp⟩
def branch : AnswerTree Bool Bool 2 := fun r i a =>
  if h : 0 < i.val then some (r && a ⟨0,h⟩) else some r

example : (branch.hypothetical coin 1 (fun _ => false)).mass (some true) = 0 := by
  norm_num [AnswerTree.hypothetical, Law.push, Law.prob, Law.mean, coin, branch]

#print axioms PcpForPpad.delimiter_steps
#print axioms PcpForPpad.AnswerTree.adaptive_bound

open Charged
example : (solve 1 ([(fun _ => 1, 0), (fun _ => 1, 1)] : List (Row ℚ 1))).ret.isNone := by
  rw [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none, (solve_spec _ _).1]
  simp [solves, Charged.residual]
  intros; grind
#print axioms PcpForPpad.Charged.solve_spec

open Macro Direction
def repeated := Circuit.wiring Boolean.signature (fun _ : Fin 8 => (0 : Fin 2))
example (x : Word 2) (i : Fin 8) : values repeated x (terminal repeated i) = x 0 :=
  terminal_value repeated x i
example {n} (I : EOLCircuitInstance n) (y : Word n) :
    cut I forward y = height I ↔ I.toEOL.P (I.toEOL.S y) = y := completion I forward y
example {n} (I : EOLCircuitInstance n) (y : Word n) :
    cut I reconstruction y = height I ↔ I.toEOL.S (I.toEOL.P y) = y := completion I reconstruction y
example {n} (I : EOLCircuitInstance n) :
    Macro.take I forward 1 (fun _ => false) 0 = (false,true) := by simp [Macro.take,perm]
#print axioms PcpForPpad.Macro.completion

example {n} (I : EOLCircuitInstance n) (b : Body) :
    (At I .fill (height I) b ↔ At I .rebuild (height I) b) ∧
    (At I .rebuild 0 b ↔ At I .copy 0 b) ∧
    (At I .copy (height I) b ↔ At I .clear (height I) b) ∧
    (At I .clear 0 b ↔ At I .fill 0 b) :=
  ⟨boundary I .fill b,boundary I .rebuild b,boundary I .copy b,boundary I .clear b⟩
#print axioms PcpForPpad.Macro.endpoint

#print axioms PcpForPpad.Macro.paths
#print axioms PcpForPpad.Macro.extract_solution

#print axioms PcpForPpad.Macro.additive
#print axioms PcpForPpad.Macro.table_action
#print axioms PcpForPpad.Macro.multiplicity

example : ∀ {n : ℕ} (I : EOLCircuitInstance n), 0 < n → I.Promise →
    FullMacrographSpec I (buildMacrograph I) := full_macrograph

-- The revised example on 00, 01, 11, 10. Normalization expands the schematic
-- eight positions to include every internal gate and every operand relay.
def twoBit : EOLCircuitInstance 2 where
  S := ⟨.gate (.gate (.gate .empty ⟨.not, ![.input 0]⟩)
    ⟨.or, ![.input 0,.input 1]⟩) ⟨.or, ![.gate 0,.input 1]⟩, ![.gate 1,.gate 2]⟩
  P := ⟨.gate (.gate (.gate .empty ⟨.not, ![.input 1]⟩)
    ⟨.and, ![.input 0,.gate 0]⟩) ⟨.and, ![.input 0,.input 1]⟩, ![.gate 1,.gate 2]⟩

example : twoBit.Promise := by
  refine ⟨?_,fun h => ?_,?_⟩
  · funext i; fin_cases i <;> rfl
  · exact Bool.noConfusion (show true = false from congrFun h 1)
  · funext i; fin_cases i <;> rfl

#guard twoBit.toEOL.S 0 == ![false,true]
#guard twoBit.toEOL.S ![false,true] == ![true,true]
#guard twoBit.toEOL.P ![true,true] == ![false,true]
#guard twoBit.toEOL.S ![true,false] == ![true,false]
#guard twoBit.toEOL.P ![true,false] == ![true,false]
#guard (twoBit.N,height twoBit,bits twoBit) == (128,64,264)
#guard (source twoBit).1 == 76
#guard cut twoBit reconstruction 0 == 52
#guard cut twoBit forward ![true,true] == 49

def sampleGraph := (buildMacrograph twoBit).ret.1
#guard sampleGraph.valid sampleGraph.source
#guard (sampleGraph.prev sampleGraph.source).isNone
#guard sampleGraph.next sampleGraph.source == some (buildMacrograph twoBit).ret.2.2
#guard sampleGraph.valid (buildMacrograph twoBit).ret.2.2
#guard sampleGraph.prev (buildMacrograph twoBit).ret.2.2 == some sampleGraph.source
#guard (Parse.complete Parse.instanceReader (fun z => z.2.encode) twoBit.encode).isSome

def sinkWord : Word (bits twoBit) :=
  let A := full twoBit ![false,true]
  let k := cut twoBit forward ![true,true]
  pack twoBit (k,fun t => if t then part twoBit .fill A k else A)

#guard sampleGraph.valid sinkWord
#guard (sampleGraph.next sinkWord).isNone
#guard (Macro.extract twoBit sinkWord).ret == ![true,true]
#print axioms PcpForPpad.full_macrograph
#print axioms PcpForPpad.macrograph_of_build

-- An oversized header must fail before recursion on the advertised size.
#guard ((Parse.circuit 2 2).run (selfDelim 2 ++ selfDelim 2 ++ selfDelim (2^80))).isNone
#guard (Parse.assignment 2 (encodeAssignment [1/2])).isNone
#guard (Parse.assignment 1 (encodeAssignment [1/2,1/3])).isNone
#guard Parse.assignment 2 (encodeAssignment [1/2,1/3]) == some ![1/2,1/3]
#guard (Parse.mesh 3).run (encodeMesh 400 [300,300,0]) == some ((400,[300,300,0]),[])
#guard (Parse.complete Parse.rat encodeRat (selfDelim 2 ++ selfDelim 4)).isNone
#guard (Parse.complete Parse.rat encodeRat (encodeRat (1/(2^80+1)))) == some (1/(2^80+1))

-- A branch can stop even though a later hypothetical query has positive mass.
def stopped : AnswerTree Bool Bool 2 := fun _ i _ => if i = 0 then none else some true
#guard (stopped.query true id 1).isNone
#guard (stopped.hypothetical coin 1 (fun _ => false)).mass (some true) == 1

-- Reusing a high-fanout input must leave each output with a separate terminal.
#guard (List.ofFn (terminal repeated)).eraseDups.length == 8
#guard (List.ofFn (fun i => values repeated ![true,false] (terminal repeated i))).all id

-- Preallocate both ends before closing the cycle.
def feedback : Builder 2 :=
  let a := ({} : Builder 0).reserve 2
  let b := a.emit (.copy 0 1) (by simp [Gate.params]) (by decide)
  b.emit (.copy 1 0) (by simp [Gate.params]) (by decide)
#guard feedback.gates.length == 2
#guard (feedback.parallel feedback).gates.length == 4
#guard (solve 1 ([(fun _ => 2, 1)] : List (Row ℚ 1))).ret == some ![1/2]
#guard (rational (1/3) (1/2)).ret == (5/6,-1/6,1/6,2/3,true)
#print axioms PcpForPpad.Charged.rational_spec


-- Execute every public frame on the source-to-sink path. Materialize the
-- current label as a bit vector after each step.
def runPath (I : EOLCircuitInstance 2) (steps : ℕ) (expected : Word (bits I)) : IO Unit := do
  let (g, rs, _) := (buildMacrograph I).ret
  let mut word := Vector.ofFn g.source
  for _ in [:steps] do
    let u := unpack I word.get
    if hs : u.1 < 4*height I then
      let r := Record.parse (rs.get ⟨u.1,hs⟩)
      unless r.accept u.2 r.write do throw (IO.userError "unexpected blocked step")
      word := Vector.ofFn (pack I (inc I u.1,r.apply u.2 r.write))
    else throw (IO.userError "invalid stage")
  unless word == Vector.ofFn expected do throw (IO.userError "unexpected endpoint")

-- From stage 76 to zero, one successful 256-step circuit, then 49 fills.
#eval runPath twoBit (256 - 76 + 256 + 49) sinkWord
