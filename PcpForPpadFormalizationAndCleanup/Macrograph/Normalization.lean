import PcpForPpadFormalizationAndCleanup.Foundations.EncodingBounds

/-! Each original record gets three slots, two operand relays followed by
its result. Each relay takes the most recent copy of its wire. The resulting
binary copy tree is a comb, with one leaf for each operand occurrence. -/
namespace PcpForPpad.Macro
open Cslib.Circuits
variable {n m g : ℕ}

/-- Auxiliary. -/
abbrev CircuitB := Circuit Boolean.signature

/-- Paper: `lem:normalize`.

[Final Version, Copy trees, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
inductive Rule (n : ℕ) where
  | input (i : Fin n)
  | const (b : Bool)
  | gate (f : Bool → Bool → Bool) (a b : ℕ)

namespace Rule

/-- Auxiliary. -/
def eval (x : Word n) (w : ℕ → Bool) : Rule n → Bool
  | .input i => x i
  | .const b => b
  | .gate f a b => f (w a) (w b)

/-- Auxiliary. -/
def port (r : Rule n) (t : Bool) : Option ℕ :=
  match r with
  | .gate _ a b => some (if t then b else a)
  | _ => none

/-- Auxiliary. -/
def copy (a : ℕ) : Rule n := .gate (fun x _ => x) a a

lemma congr {r : Rule n} {x x' : Word n} {w w' : ℕ → Bool}
    (hi : ∀ i, r = .input i → x i = x' i)
    (hw : ∀ t a, r.port t = some a → w a = w' a) : r.eval x w = r.eval x' w' := by
  cases r with
  | input i => exact hi i rfl
  | const => rfl
  | gate f a b => exact congrArg₂ f (hw false a rfl) (hw true b rfl)

end Rule

/-- Auxiliary. -/
def addr : Wire n g → ℕ
  | .input i => i
  | .gate i => n + i

lemma addr_lt (w : Wire n g) : addr w < n + g := by cases w <;> simp [addr]; omega

lemma earlier (p : Program Boolean.signature n g) (i : Fin g)
    (j : Fin (Boolean.signature.Arity (p.lines i).op)) :
    addr ((p.lines i).wires j) < n + i.val := by
  induction p with
  | empty => exact Fin.elim0 i
  | gate p l ih =>
    have e {k} (w : Wire n k) : addr (Wire.Renaming.castSucc w) = addr w := by cases w <;> rfl
    cases i using Fin.lastCases with
    | last => revert j; rw [Program.lines_gate_last]; intro j; erw [e]; apply addr_lt
    | cast i => revert j; rw [Program.lines_gate_castSucc]; intro j; erw [e]; apply ih

/-- Auxiliary. -/
def operation (l : Line Boolean.signature n g) : Rule n :=
  match l with
  | ⟨.const b,_⟩ => .const b
  | ⟨.not,w⟩ => .gate (fun a _ => !a) (addr (w 0)) (addr (w 0))
  | ⟨.and,w⟩ => .gate (· && ·) (addr (w 0)) (addr (w 1))
  | ⟨.or,w⟩ => .gate (· || ·) (addr (w 0)) (addr (w 1))

variable (c : CircuitB n m)

/-- Auxiliary. -/
def raw (i : ℕ) : Rule n :=
  if h : i < n then .input ⟨i,h⟩
  else if h : i - n < c.size then operation (c.program.lines ⟨i-n,h⟩)
  else if h : i - (n+c.size) < m then .copy (addr (c.outputs ⟨_,h⟩))
  else .const false

/-- Auxiliary. -/
def trace (x : Word n) (i : ℕ) : Bool :=
  if h : i < n then x ⟨i,h⟩
  else if h : i - n < c.size then c.program.eval Boolean.interpretation x ⟨i-n,h⟩
  else if h : i - (n+c.size) < m then c.eval Boolean.interpretation x ⟨_,h⟩
  else false

lemma trace_addr (x : Word n) (w : Wire n c.size) :
    trace c x (addr w) = c.program.trace Boolean.interpretation x w := by
  cases w with
  | input i => simp [addr, trace]
  | gate i => simp [addr, trace, i.isLt, Program.trace, Wire.elim]

lemma raw_eval (x : Word n) (i : ℕ) :
    (raw c i).eval x (trace c x) = trace c x i := by
  have line (l : Line Boolean.signature n c.size) :
      (operation l).eval x (trace c x) =
        l.eval Boolean.interpretation x (c.program.eval Boolean.interpretation x) := by
    obtain ⟨o,w⟩ := l
    cases o <;> simp only [operation, Rule.eval, trace_addr] <;> rfl
  unfold raw trace
  split_ifs
  · rfl
  · exact (line _).trans (c.program.lines_eval _ _ _)
  · exact trace_addr c x _
  · rfl

lemma raw_port {i a : ℕ} {t : Bool} (h : (raw c i).port t = some a) :
    a < i ∧ a < n + c.size := by
  have aux (l : Line Boolean.signature n c.size) (he : (operation l).port t = some a) :
      ∃ j, addr (l.wires j) = a := by
    obtain ⟨o,w⟩ := l
    cases o <;> cases t <;> simp [operation, Rule.port] at he
    all_goals first | exact ⟨0,he⟩ | exact ⟨1,he⟩
  unfold raw at h
  split_ifs at h with hi hg ho
  · contradiction
  · obtain ⟨j,rfl⟩ := aux _ h
    have := earlier c.program ⟨i-n,hg⟩ j
    simp only at this
    exact ⟨by omega, addr_lt _⟩
  · simp [Rule.copy,Rule.port] at h
    subst a
    have := addr_lt (c.outputs ⟨_,ho⟩)
    omega
  · contradiction

/-- Auxiliary. -/
def tag (j : ℕ) : Option ℕ :=
  if j % 3 = 2 then some (j/3) else (raw c (j/3)).port (j % 3 == 1)

/-- Auxiliary. -/
def previous (j : ℕ) := Nat.findGreatest (fun k => tag c k = tag c j) (j-1)

/-- Auxiliary. -/
def reroute (j : ℕ) : Rule n → Rule n
  | .gate f _ _ => .gate f (j-2) (j-1)
  | r => r

/-- Paper: `lem:normalize`.

[Final Version, Copy trees, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
def normalize (j : ℕ) : Rule n :=
  if j % 3 = 2 then reroute j (raw c (j/3))
  else if (tag c j).isSome then .copy (previous c j) else .const false

/-- Auxiliary. -/
def values (x : Word n) (j : ℕ) : Bool :=
  ((tag c j).map (trace c x)).getD false

lemma relay {j : ℕ} (hj : j % 3 ≠ 2) (h : (tag c j).isSome) :
    previous c j < j ∧ tag c (previous c j) = tag c j ∧
    ∃ a < n + c.size, tag c j = some a := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp h
  have he := ha
  simp only [tag, ite_eq_right hj] at he
  obtain ⟨hl,hu⟩ := raw_port c he
  have ht : tag c (3*a+2) = tag c j := by
    rw [ha, tag, ite_eq_left (by omega), show (3*a+2)/3 = a by omega]
  exact ⟨lt_of_le_of_lt (Nat.findGreatest_le _) (by omega),
    Nat.findGreatest_spec (P := fun k => tag c k = tag c j) (show 3*a+2 ≤ j-1 by omega) ht, a, hu, ha⟩

lemma result_tag (i : ℕ) : tag c (3*i+2) = some i := by
  rw [tag, ite_eq_left (by omega), show (3*i+2)/3 = i by omega]

/-- Every normalized equation is satisfied by the original trace.
Paper: `lem:normalize`.

[Final Version, Copy trees, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
theorem normalize_eval (x : Word n) (j : ℕ) :
    (normalize c j).eval x (values c x) = values c x j := by
  unfold normalize
  split_ifs with hj ht
  · have e : values c x j = trace c x (j/3) := by simp [values, tag, hj]
    rw [e, ← raw_eval]
    cases h : raw c (j/3) with
    | input | const => rfl
    | gate f a b =>
      have port (k : ℕ) (hk : k/3 = j/3) (hm : k%3 ≠ 2) :
          values c x k = trace c x (if k%3 = 1 then b else a) := by
        simp [values, tag, hm, hk, h, Rule.port]
      simp only [reroute, Rule.eval]
      rw [port (j-2) (by omega) (by omega), port (j-1) (by omega) (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
  · simp [Rule.copy, Rule.eval, values, (relay c hj ht).2.1]
  · simp [Rule.eval, values, Option.not_isSome_iff_eq_none.mp ht]

lemma port_kind {j a : ℕ} {t : Bool} (he : (normalize c j).port t = some a) :
    (j % 3 = 2 ∧ a = (if t then j-1 else j-2)) ∨
    (j % 3 ≠ 2 ∧ (tag c j).isSome ∧ a = previous c j) := by
  unfold normalize at he
  split_ifs at he with hj ht
  · left
    cases hr : raw c (j/3) <;> simp [hr,reroute,Rule.port] at he
    exact ⟨hj, he.symm⟩
  · simp [Rule.copy,Rule.port] at he
    exact .inr ⟨hj,ht,he.symm⟩
  · contradiction

lemma causal {j a : ℕ} {t : Bool} (he : (normalize c j).port t = some a) : a < j := by
  rcases port_kind c he with ⟨hj,rfl⟩ | ⟨hj,ht,rfl⟩
  · split <;> omega
  · exact (relay c hj ht).1

/-- Readers of a wire are unique within each of the two kinds of row.
Paper: `lem:normalize`.

[Final Version, Copy trees, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
theorem fanout {j k a : ℕ} {s t : Bool} (hj : (normalize c j).port s = some a)
    (hk : (normalize c k).port t = some a) (same : j%3 = 2 ↔ k%3 = 2) : j = k := by
  have unique {u v : ℕ} (hu : u % 3 ≠ 2) (ht : (tag c u).isSome)
      (hv : v % 3 ≠ 2) (hw : (tag c v).isSome)
      (he : previous c u = previous c v) : v ≤ u := by
    by_contra! h
    have e := (relay c hu ht).2.1.symm.trans ((congrArg (tag c) he).trans (relay c hv hw).2.1)
    have hl : u ≤ previous c v := Nat.le_findGreatest (by omega) e
    have := (relay c hu ht).1
    omega
  rcases port_kind c hj with ⟨h,rfl⟩ | ⟨h,ht,rfl⟩ <;>
    rcases port_kind c hk with ⟨g,e⟩ | ⟨g,gt,e⟩
  · split_ifs at e <;> omega
  · exact (g (same.mp h)).elim
  · exact (h (same.mpr g)).elim
  · exact le_antisymm (unique g gt h ht e.symm) (unique h ht g gt e)

/-- Auxiliary. -/
def start (i : Fin n) : ℕ := 3 * i.val + 2
/-- Auxiliary. -/
def terminal (i : Fin m) : ℕ := 3 * (n + c.size + i.val) + 2

lemma input_value (x : Word n) (i : Fin n) : values c x (start i) = x i := by
  simp [values,start,result_tag,trace,i.isLt]

/-- Paper: `lem:normalize`.

[Final Version, Copy trees, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
theorem terminal_value (x : Word n) (i : Fin m) :
    values c x (terminal c i) = c.eval Boolean.interpretation x i := by
  simp only [values,terminal,result_tag,Option.map_some,Option.getD_some,trace]
  split_ifs with h h' h'' <;> try omega
  congr 1
  ext
  simp

lemma terminal_inj : Function.Injective (terminal c) := by
  intro i j h
  unfold terminal at h
  exact Fin.ext (by omega)

lemma input_inj : Function.Injective (start (n := n)) := by
  intro i j h
  unfold start at h
  exact Fin.ext (by omega)

/-- Paper: `lem:normalize`.

[Final Version, Copy trees, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
theorem terminal_unused (i : Fin m) (j : ℕ) (t : Bool) :
    (normalize c j).port t ≠ some (terminal c i) := by
  intro h
  rcases port_kind c h with ⟨hj,e⟩ | ⟨hj,ht,e⟩
  · unfold terminal at e; split at e <;> omega
  · obtain ⟨_,hk,a,ha,he⟩ := relay c hj ht
    rw [← e, terminal, result_tag, he, Option.some.injEq] at hk
    omega

lemma input_site {j : ℕ} {i : Fin n} (h : normalize c j = .input i) : j = start i := by
  unfold normalize at h
  split_ifs at h with hj ht <;> try contradiction
  unfold raw at h
  split_ifs at h with h₁ h₂ h₃
  · cases h; unfold start; simp only; omega
  · generalize c.program.lines _ = l at h
    obtain ⟨o,w⟩ := l
    cases o <;> contradiction
  · contradiction
  · contradiction

end PcpForPpad.Macro
