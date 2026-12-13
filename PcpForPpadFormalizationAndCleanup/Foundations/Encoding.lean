import PcpForPpadFormalizationAndCleanup.Foundations.EncodingBounds

/-! Parsers return the unused suffix. Complete decoders recheck the canonical
encoding, so truncated, overlong and non-reduced inputs cannot be accepted. -/
namespace PcpForPpad
namespace Parse
open Cslib.Circuits

/-- Auxiliary. -/
abbrev Bits := List Bool
/-- Auxiliary. -/
abbrev Reader (α : Type) := StateT Bits Option α

variable {α : Type} {n m g : ℕ}

/-- Paper: `lem:parse`.

[Final Version, Parsing bit streams, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
def complete (p : Reader α) (enc : α → Bits) (s : Bits) : Option α := do
  let (x, []) ← p.run s | none
  if enc x = s then some x else none

lemma complete_iff (p : Reader α) (enc : α → Bits) (s : Bits) (x : α) :
    complete p enc s = some x ↔ p.run s = some (x, []) ∧ enc x = s := by
  simp [complete, Option.bind_eq_some_iff]
  grind

/-- Auxiliary. -/
def digits : Bits → Option (Bits × Bits)
  | false :: true :: s => some ([], s)
  | a :: b :: s => if a = b then (digits s).map (fun (l, t) => (a :: l, t)) else none
  | _ => none

lemma digits_read (l s : Bits) :
    digits (l.flatMap (fun b => [b,b]) ++ false :: true :: s) = some (l,s) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [digits, ih]

/-- Auxiliary. -/
def value : Bits → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * value l

lemma value_bits (f k : ℕ) (h : k ≤ f) : value (bitsLE f k) = k := by
  induction f generalizing k with
  | zero => simp [bitsLE, value, Nat.eq_zero_of_le_zero h]
  | succ f ih =>
    rw [bitsLE]
    split
    · simp_all [value]
    rw [value, ih _ (by omega)]
    simp [Bool.toNat]
    split <;> omega

/-- Auxiliary. -/
def nat : Reader ℕ := fun s => (digits s).map fun (l,t) => (value l.reverse,t)

/-- Paper: `lem:parse`.

[Final Version, Parsing bit streams, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
@[simp] theorem nat_read (k : ℕ) (s : Bits) : nat.run (selfDelim k ++ s) = some (k,s) := by
  simp [nat, StateT.run, selfDelim, digits_read]
  cases k with
  | zero => rfl
  | succ k => simp [binDigits, value_bits]

/-- Auxiliary. -/
def rat : Reader ℚ := do
  let a ← nat
  let b ← nat
  if b = 0 then failure else return (a : ℚ) / b

/-- Paper: `lem:parse`.

[Final Version, Parsing bit streams, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
@[simp] theorem rat_read (q : ℚ) (s : Bits) (h : 0 ≤ q) :
    rat.run (encodeRat q ++ s) = some (q,s) := by
  simp [rat, encodeRat, StateT.run_bind, q.den_ne_zero]
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr h), Rat.num_div_den]

/-- Auxiliary. -/
def index (k : ℕ) : Reader (Fin k) := do
  let i ← nat
  if h : i < k then return ⟨i,h⟩ else failure

@[simp] lemma index_read (i : Fin n) (s : Bits) :
    (index n).run (selfDelim i ++ s) = some (i,s) := by
  simp [index, StateT.run_bind, i.isLt]

/-- Auxiliary. -/
def wire (n g : ℕ) : Reader (Wire n g)
  | [] => none
  | false :: s => (index n s).map fun (i,t) => (.input i,t)
  | true :: s => (index g s).map fun (i,t) => (.gate i,t)

@[simp] lemma wire_read (w : Wire n g) (s : Bits) :
    (wire n g).run (encodeWire w ++ s) = some (w,s) := by
  have aux (k : ℕ) (i : Fin k) : index k (selfDelim i ++ s) = some (i,s) := index_read i s
  cases w <;> simp [StateT.run, encodeWire, wire, aux]

/-- Auxiliary. -/
def vector (p : Reader α) : (k : ℕ) → Reader (Fin k → α)
  | 0 => pure Fin.elim0
  | k+1 => do
    let a ← p
    let f ← vector p k
    return Fin.cons a f

lemma vector_read {p : Reader α} {enc : α → Bits}
    (hp : ∀ a s, p.run (enc a ++ s) = some (a,s)) (x : Fin n → α) (s : Bits) :
    (vector p n).run ((List.ofFn fun i => enc (x i)).flatten ++ s) = some (x,s) := by
  induction n with
  | zero => simp [vector, Subsingleton.elim (α := Fin 0 → α) Fin.elim0 x]
  | succ n ih =>
    simp [vector, List.ofFn_succ, StateT.run_bind, hp, ih (fun i => x i.succ)]
    funext j
    cases j using Fin.cases <;> simp

/-- Auxiliary. -/
def op : Reader Boolean.Op
  | false :: false :: b :: s => some (.const b,s)
  | false :: true :: false :: s => some (.not,s)
  | false :: true :: true :: s => some (.and,s)
  | true :: false :: false :: s => some (.or,s)
  | _ => none

@[simp] lemma op_read (o : Boolean.Op) (s : Bits) :
    op.run (boolOpCode o ++ s) = some (o,s) := by
  cases o with
  | const b => cases b <;> rfl
  | _ => rfl

/-- Auxiliary. -/
def line (n g : ℕ) : Reader (Line Boolean.signature n g) := do
  let o ← op
  return ⟨o, ← vector (wire n g) (Boolean.signature.Arity o)⟩

@[simp] lemma line_read (l : Line Boolean.signature n g) (s : Bits) :
    (line n g).run (encodeLine l ++ s) = some (l,s) := by
  simp [line, encodeLine, StateT.run_bind, vector_read wire_read]

/-- Auxiliary. -/
def program (n : ℕ) : (g : ℕ) → Reader (Program Boolean.signature n g)
  | 0 => pure .empty
  | k+1 => do return .gate (← program n k) (← line n k)

@[simp] lemma program_read (p : Program Boolean.signature n g) (s : Bits) :
    (program n g).run (p.foldl (fun acc l => acc ++ encodeLine l) [] ++ s) = some (p,s) := by
  induction p generalizing s with
  | empty => rfl
  | gate p l ih => simp [program, StateT.run_bind, ih]

/-- Auxiliary. -/
def remaining : Reader ℕ := fun s => some (s.length,s)

/-- Reject impossible dimensions before recursing on a binary gate count.
Auxiliary. -/
def circuit (n m : ℕ) : Reader (Circuit Boolean.signature n m) := do
  let len ← remaining
  let i ← nat
  let j ← nat
  let k ← nat
  if i = n ∧ j = m ∧ 3*k + m + 6 ≤ len then
    return ⟨← program n k, ← vector (wire n k) m⟩
  else failure

/-- Paper: `lem:parse`.

[Final Version, Parsing bit streams, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
@[simp] theorem circuit_read (c : Circuit Boolean.signature n m) (s : Bits) :
    (circuit n m).run (encodeBoolCircuit c ++ s) = some (c,s) := by
  have hl : 3*c.size + m + 6 ≤ (encodeBoolCircuit c ++ s).length := by
    rw [List.length_append]
    exact (circuit_size_le c).trans (Nat.le_add_right _ _)
  have he (t : Bits) : remaining.run t = some (t.length,t) := rfl
  simp only [circuit, StateT.run_bind,he]
  simp only [encodeBoolCircuit,List.append_assoc,List.length_append] at hl ⊢
  simp [vector_read wire_read, hl, -List.length_flatten]

/-- Auxiliary. -/
def peekNat : Reader ℕ := fun s => (nat.run s).map fun v => (v.1,s)

/-- Auxiliary. -/
def instanceReader : Reader (Σ n, EOLCircuitInstance n) := do
  let n ← peekNat
  return ⟨n, ← circuit n n, ← circuit n n⟩

/-- Paper: `lem:parse`.

[Final Version, Parsing bit streams, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem instance_read (I : EOLCircuitInstance n) (s : Bits) :
    instanceReader.run (I.encode ++ s) = some (⟨n,I⟩,s) := by
  have look (k : ℕ) (t : Bits) : peekNat.run (selfDelim k ++ t) = some (k,selfDelim k ++ t) := by
    change (nat.run _).map _ = _
    rw [nat_read]; rfl
  have h : peekNat.run (I.encode ++ s) =
      some (n,I.encode ++ s) := by
    simp only [EOLCircuitInstance.encode, encodeBoolCircuit, List.append_assoc]; apply look
  simp only [instanceReader, StateT.run_bind, h]
  simp [EOLCircuitInstance.encode]

/-- Auxiliary. -/
def many (p : Reader α) : ℕ → Reader (List α)
  | 0 => fun s => if s.isEmpty then some ([],[]) else none
  | k+1 => fun s => if s.isEmpty then some ([],[]) else
      (do return (← p) :: (← many p k) : Reader (List α)).run s

lemma many_read {p : Reader α} {enc : α → Bits} {xs : List α}
    (h : ∀ a ∈ xs, enc a ≠ [] ∧ ∀ s, p.run (enc a ++ s) = some (a,s))
    {k : ℕ} (hk : xs.length ≤ k) : (many p k).run (xs.flatMap enc) = some (xs,[]) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons a xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      obtain ⟨hne, ha⟩ := h a (by simp)
      have ht := ih (fun x hx => h x (by simp [hx])) (k := k) (by simpa using hk)
      rw [List.flatMap_cons]
      change (if (enc a ++ _).isEmpty then _ else _) = _
      simp [hne, StateT.run_bind, ha, ht]

/-- Paper: `lem:parse`.

[Final Version, Parsing bit streams, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem assignment_read (xs : List ℚ) (h : ∀ x ∈ xs, 0 ≤ x) :
    (many rat xs.length).run (encodeAssignment xs) = some (xs,[]) := by
  apply many_read _ le_rfl
  intro x hx
  exact ⟨by simp [encodeRat, selfDelim], fun s => rat_read _ _ (h x hx)⟩

/-- Auxiliary. -/
def gate (n : ℕ) : Reader (Gate ℚ (Fin n)) := fun bits =>
  let i := index n
  let binary (f : Fin n → Fin n → Fin n → Gate ℚ (Fin n)) : Reader (Gate ℚ (Fin n)) :=
    do return f (← i) (← i) (← i)
  match bits with
  | false :: false :: false :: false :: s =>
    (do let z ← i; return .const (← rat) z : Reader (Gate ℚ (Fin n))).run s
  | false :: false :: false :: true :: s =>
    (do let a ← i; let z ← i; return .scale (← rat) a z : Reader (Gate ℚ (Fin n))).run s
  | false :: false :: true :: false :: s =>
    (do return .copy (← i) (← i) : Reader (Gate ℚ (Fin n))).run s
  | false :: false :: true :: true :: s => (binary .add).run s
  | false :: true :: false :: false :: s => (binary .sub).run s
  | false :: true :: false :: true :: s => (binary .less).run s
  | false :: true :: true :: false :: s => (binary .or).run s
  | false :: true :: true :: true :: s => (binary .and).run s
  | true :: false :: false :: false :: s =>
    (do return .not (← i) (← i) : Reader (Gate ℚ (Fin n))).run s
  | _ => none

lemma gate_read (g : Gate ℚ (Fin n)) (h : ∀ q ∈ g.params, 0 ≤ q) (s : Bits) :
    (gate n).run (g.encode ++ s) = some (g,s) := by
  cases g <;> simp [Gate.params] at h <;>
    rw [StateT.run] <;> simp [gate, Gate.encode, Gate.typeCode, StateT.run_bind, *]

/-- Auxiliary. -/
def unary : Reader ℕ
  | [] => none
  | false :: s => some (0,s)
  | true :: s => (unary s).map fun (i,t) => (i+1,t)

lemma unary_read (k : ℕ) (s : Bits) : unary (List.replicate k true ++ false :: s) = some (k,s) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, unary, ih]

/-- Auxiliary. -/
def allGates (k : ℕ) : Reader (List (Gate ℚ (Fin k))) := fun s => (many (gate k) s.length).run s

/-- Paper: `lem:parse`.

[Final Version, Parsing bit streams, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
def generalized : Reader GCircuit := do
  let k ← unary
  let gs ← allGates k
  if h : gs ≠ [] ∧ (∀ g ∈ gs, ∀ q ∈ g.params, 0 ≤ q ∧ q ≤ 1) ∧ (gs.map Gate.out).Nodup then
    return ⟨k,gs,h.1,h.2.1,h.2.2⟩
  else failure

/-- Paper: `lem:parse`.

[Final Version, Parsing bit streams, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem generalized_read (G : GCircuit) : complete generalized GCircuit.encode G.encode = some G := by
  rw [complete_iff]
  refine ⟨?_,rfl⟩
  have len (gs : List (Gate ℚ (Fin G.numNodes))) : gs.length ≤ (gs.flatMap Gate.encode).length := by
    induction gs with
    | nil => simp
    | cons a gs ih =>
      have : 1 ≤ a.encode.length := by cases a <;> simp [Gate.encode, Gate.typeCode]
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have ht := many_read (p := gate G.numNodes) (fun g hg =>
    ⟨by cases g <;> simp [Gate.encode, Gate.typeCode],
      gate_read g fun q hq => (G.params_mem g hg q hq).1⟩) (len G.gates)
  have he : unary.run G.encode = some (G.numNodes, G.gates.flatMap Gate.encode) := by
    simp only [GCircuit.encode, List.append_assoc, List.cons_append, List.nil_append, StateT.run]
    apply unary_read
  change (allGates G.numNodes).run (G.gates.flatMap Gate.encode) = some (G.gates,[]) at ht
  simp [generalized, StateT.run_bind, he, ht, G.gates_ne_nil, G.outputs_nodup]
  rw [dite_eq_left G.params_mem]; rfl

/-- Fixed-width assignments reject a short list as well as a trailing record.
Paper: `lem:parse`.

[Final Version, Parsing bit streams, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
def assignment (k : ℕ) (s : Bits) : Option (Fin k → ℚ) := do
  let xs ← complete (many rat k) encodeAssignment s
  if h : xs.length = k then return fun i => xs.get (i.cast h.symm) else none

/-- Paper: `lem:parse`.

[Final Version, Parsing bit streams, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem assignment_round (x : Fin n → ℚ) (h : ∀ i, 0 ≤ x i) :
    assignment n (encodeAssignment (List.ofFn x)) = some x := by
  have he : complete (many rat n) encodeAssignment (encodeAssignment (List.ofFn x)) =
      some (List.ofFn x) := by
    rw [complete_iff]
    refine ⟨?_,rfl⟩
    simpa using assignment_read (List.ofFn x) (by simpa using h)
  simp [assignment,he]

/-- Auxiliary. -/
def mesh (k : ℕ) : Reader (ℕ × List ℕ) := do return (← nat, ← many nat k)

/-- Paper: `lem:parse`.

[Final Version, Parsing bit streams, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem mesh_read (q : ℕ) (xs : List ℕ) :
    (mesh xs.length).run (encodeMesh q xs) = some ((q,xs),[]) := by
  have he := many_read (p := nat) (enc := selfDelim) (xs := xs)
    (fun x _ => ⟨by simp [selfDelim],nat_read x⟩) le_rfl
  simp [mesh,encodeMesh,StateT.run_bind,he]

end Parse
end PcpForPpad
