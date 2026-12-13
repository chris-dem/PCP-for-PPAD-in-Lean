import PcpForPpadFormalizationAndCleanup.Macrograph.Schedule

/-! Public frame data. Addresses identify the tape and the physical slot.
Missing operands read zero. No test below needs the whole label. -/
namespace PcpForPpad.Macro
open Direction Phase
variable {n : ℕ} (I : EOLCircuitInstance n)

/-- Auxiliary. -/
abbrev Address := Bool × ℕ
/-- Auxiliary. -/
def peek (b : Body) : Option Address → Bool
  | none => false
  | some (t,j) => (b t j).1

/-- Auxiliary. -/
def Rule.fn : Rule n → Bool → Bool → Bool
  | .const b => fun _ _ => b
  | .input _ => fun a _ => a
  | .gate f _ _ => f

/-- Auxiliary. -/
def Rule.addr (ext : Fin n → Address) (int : ℕ → Address) (r : Rule n) (t : Bool) :
    Option Address :=
  match r with
  | .input i => some (ext i)
  | _ => (r.port t).map int

lemma addresses (ext : Fin n → Address) (int : ℕ → Address) (r : Rule n) (b : Body) :
    r.fn (peek b (r.addr ext int false)) (peek b (r.addr ext int true)) =
      r.eval (fun i => peek b (some (ext i))) (fun j => peek b (some (int j))) := by
  cases r <;> rfl

variable (p : Phase)

/-- Auxiliary. -/
def external (i : Fin n) : Address :=
  (!side p, if p = fill then terminal I.S i else start i)
/-- Auxiliary. -/
def internal (j : ℕ) : Address := (side p,site I p j)
/-- Auxiliary. -/
def link (i : Fin n) := internal I p (terminal (first I (order p)) i)

/-- Auxiliary. -/
def instruction (k : ℕ) : Rule n :=
  if k < span I then normalize (first I (order p)) k
  else normalize (second I (order p)) (k-span I)

/-- Auxiliary. -/
def operand (t : Bool) (k : ℕ) : Option Address :=
  if computed p then
    if k < span I then (instruction I p k).addr (external I p) (internal I p) t
    else (instruction I p k).addr (link I p) (fun j => internal I p (span I+j)) t
  else some (!side p,k)

/-- Auxiliary. -/
def target (k : ℕ) :=
  (List.finRange n).find? fun i => decide (comparison I (order p) i = k)

/-- Auxiliary. -/
def extra (k : ℕ) := if computed p then (target I p k).map (external I p) else none

/-- Paper: `lem:tables`.

[Final Version, Frame tables, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
structure Record where
  dest : Address
  write : Bool
  arg : Bool → Option Address
  op : Bool → Bool → Bool
  cmp : Option Address

/-- Paper: `lem:tables`.

[Final Version, Frame tables, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
def record (k : ℕ) : Record :=
  ⟨internal I p k, growing p, fun t => operand I p t k,
    if computed p then (instruction I p k).fn else fun a _ => a, extra I p k⟩

namespace Record
variable (r : Record) (b : Body)

/-- Auxiliary. -/
def bit := r.op (peek b (r.arg false)) (peek b (r.arg true))

/-- Auxiliary. -/
def accept (w : Bool) := !w || r.cmp.isNone || (r.bit b == peek b r.cmp)

/-- Auxiliary. -/
def apply (w : Bool) : Body :=
  Function.update b r.dest.1
    (Function.update (b r.dest.1) r.dest.2 (if w then (r.bit b,true) else (false,false)))

end Record

lemma peek_external (b : Body) (i : Fin n) :
    peek b (some (external I p i)) = parameter I p (anchor p b) i := by
  cases p <;> rfl

lemma bit_read (k : ℕ) (b : Body) : (record I p k).bit b = read I p k b := by
  simp only [Record.bit,record,read,operand]
  split <;> rename_i h
  · unfold step instruction
    split <;> rw [addresses] <;> simp only [peek_external] <;> rfl
  · rfl

lemma target_iff (k : ℕ) (i : Fin n) :
    target I p k = some i ↔ comparison I (order p) i = k := by
  constructor
  · intro h; exact of_decide_eq_true (List.find?_some (p := fun j =>
      decide (comparison I (order p) j = k)) h)
  · intro h
    cases he : target I p k with
    | none =>
      have := List.find?_eq_none.mp he i (by simp)
      simp [h] at this
    | some j =>
      have hj := List.find?_some he
      simp only [decide_eq_true_eq,← h, comparison, Nat.add_right_inj] at hj
      rw [terminal_inj _ hj]

/-- Every input, including a malformed tape, has the same local update and
flag as the abstract proposal.
Paper: `lem:tables`.

[Final Version, Frame tables, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem record_spec (k : ℕ) (w : Bool) (b : Body) :
    (record I p k).apply b w = edit I p k w b ∧
    ((record I p k).accept b w ↔ Flag I p k w b) := by
  constructor
  · rw [Record.apply,bit_read]; rfl
  · rw [Record.accept,bit_read]
    cases w
    · simp [Flag]
    · by_cases hp : computed p = true
      · cases ht : target I p k with
        | none =>
          have he (i : Fin n) : comparison I (order p) i ≠ k := by rw [ne_eq,← target_iff,ht]; simp
          simp [record,extra,hp,ht,Flag,check,he]
        | some i =>
          have he (j : Fin n) : comparison I (order p) j = k ↔ i = j := by
            rw [← target_iff,ht, Option.some.injEq]
          simp [record,extra,hp,ht,Flag,check,he,peek_external]
      · simp [record,extra,hp,Flag]

lemma internal_inj : Function.Injective (internal I p) := by
  intro j k h
  have he := congrArg Prod.snd h
  exact (Function.LeftInverse.injective (perm_perm I (order p))) he

lemma external_inj : Function.Injective (external I p) := by
  intro i j h
  simp only [external,Prod.mk.injEq,true_and] at h
  split at h
  · exact terminal_inj _ h
  · exact input_inj h

/-- Auxiliary. -/
def kind (r : Rule n) (k : ℕ) : Bool × Bool :=
  (match r with | .input _ => true | _ => false, k % 3 == 2)

lemma bounded_port {c : CircuitB n n} {ext : Fin n → Address} {int : ℕ → Address}
    (he : Function.Injective ext) (hi : Function.Injective int) {j k : ℕ} {a : Address}
    {s t : Bool} (hj : (normalize c j).addr ext int s = some a)
    (hk : (normalize c k).addr ext int t = some a)
    (h : kind (normalize c j) j = kind (normalize c k) k) : j = k := by
  have hm : j%3 = 2 ↔ k%3 = 2 := by
    have := congrArg Prod.snd h
    simpa [kind] using this
  have aux {l : ℕ} {u : Bool} (hl : (normalize c l).addr ext int u = some a) :
      ((∃ i, normalize c l = .input i ∧ ext i = a) ∧ (kind (normalize c l) l).1 = true) ∨
      ((∃ i, (normalize c l).port u = some i ∧ int i = a) ∧ (kind (normalize c l) l).1 = false) := by
    cases e : normalize c l <;> simp [e, Rule.addr,Rule.port,kind] at hl ⊢ <;> assumption
  rcases aux hj with ⟨⟨i,ej,eqj⟩,hj'⟩ | ⟨⟨i,ej,eqj⟩,hj'⟩ <;>
    rcases aux hk with ⟨⟨l,ek,eqk⟩,hk'⟩ | ⟨⟨l,ek,eqk⟩,hk'⟩
  · rw [input_site _ ej,input_site _ ek,he (eqj.trans eqk.symm)]
  · simp [h,hk'] at hj'
  · simp [h,hk'] at hj'
  · obtain rfl := hi (eqj.trans eqk.symm)
    exact fanout _ ej ek hm

/-- Auxiliary. -/
def channel (k : ℕ) : Bool × Bool × Bool :=
  (decide (k < span I),kind (instruction I p k) (if k < span I then k else k-span I))

/-- At most one reader per channel, hence at most eight rows for an
operand and one extra row for a comparison.
Paper: `lem:tables`.

[Final Version, Frame tables, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem multiplicity {j k : ℕ} {a : Address} {s t : Bool} :
    ((record I p j).arg s = some a → (record I p k).arg t = some a →
      channel I p j = channel I p k → j = k) ∧
    ((record I p j).cmp = some a → (record I p k).cmp = some a → j = k) := by
  constructor
  · intro hj hk hc
    simp only [record,operand] at hj hk
    simp only [channel, Prod.mk.injEq,decide_eq_decide] at hc
    by_cases h : computed p = true
    · by_cases h₁ : j < span I
      · have h₂ := hc.1.mp h₁
        simp [h,h₁,h₂,instruction] at hj hk hc
        exact bounded_port (external_inj I p) (internal_inj I p) hj hk hc
      · have h₂ := mt hc.1.mpr h₁
        simp [h,h₁,h₂,instruction] at hj hk hc
        have hl : Function.Injective (link I p) := (internal_inj I p).comp (terminal_inj _)
        have hi : Function.Injective (fun l => internal I p (span I+l)) :=
          fun _ _ e => Nat.add_left_cancel (internal_inj I p e)
        have := bounded_port hl hi hj hk hc
        omega
    · simp [h] at hj hk; exact congrArg Prod.snd (hj.trans hk.symm)
  · intro hj hk
    by_cases h : computed p = true
    · simp only [record,extra,h,↓reduceIte,Option.map_eq_some_iff] at hj hk
      obtain ⟨i,hi,ei⟩ := hj
      obtain ⟨l,hl,el⟩ := hk
      obtain rfl := external_inj I p (ei.trans el.symm)
      exact ((target_iff _ _ _ _).mp hi).symm.trans ((target_iff _ _ _ _).mp hl)
    · simp [record,extra,h] at hj

lemma internal_lt {k : ℕ} (h : k < height I) : (internal I p k).2 < height I :=
  (perm_lt I (order p) k).mpr h

lemma external_lt (i : Fin n) : (external I p i).2 < height I := by
  obtain ⟨hl,hr,_⟩ := fits I forward i
  change terminal I.S i < _ at hr
  simp only [external,height]
  split <;> omega

lemma normalize_lt (c : CircuitB n n) (ext : Fin n → Address) (int : ℕ → Address)
    (j : ℕ) (t : Bool) (he : ∀ i, (ext i).2 < height I)
    (hi : ∀ a < j, (int a).2 < height I) :
    ∀ a ∈ (normalize c j).addr ext int t, a.2 < height I := by
  intro a ha
  have aux {r : Rule n} (e : normalize c j = r) (h : r.addr ext int t = some a) :
      a.2 < height I := by
    cases r with
    | input i => cases h; exact he _
    | const => contradiction
    | gate f x y =>
      have hl := causal c (t := t) (a := if t then y else x) (j := j) (by rw [e]; rfl)
      cases h
      exact hi _ hl
  exact aux rfl ha

/-- Auxiliary. -/
def Record.Fits (h : ℕ) (r : Record) :=
  r.dest.2 < h ∧ (∀ t, ∀ a ∈ r.arg t, a.2 < h) ∧ ∀ a ∈ r.cmp, a.2 < h

lemma record_fits {k : ℕ} (hk : k < height I) : (record I p k).Fits (height I) := by
  refine ⟨internal_lt I p hk,?_,?_⟩
  · intro t
    simp only [record,operand,instruction]
    split_ifs with hp hs
    · exact normalize_lt I _ _ _ _ _ (external_lt I p)
        (fun _ ha => internal_lt I p (ha.trans hk))
    · apply normalize_lt
      · intro i
        have := (fits I (order p) i).2.1
        exact internal_lt I p (by unfold height; omega)
      · intro a ha
        exact internal_lt I p (by omega)
    · simpa using hk
  · simp only [record,extra]
    split
    · intro a ha
      obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp ha
      exact external_lt I p i
    · simp

/-! A delta has one ternary coefficient per array. The same vector acts on
all field inputs, independently of any Boolean validity condition. -/
/-- Auxiliary. -/
abbrev Axis := Bool × Bool
/-- Auxiliary. -/
abbrev Alphabet := Axis → Option Bool
/-- Auxiliary. -/
def valueAt (b : Body) (a : Axis) (j : ℕ) : Bool :=
  if a.2 then (b a.1 j).2 else (b a.1 j).1

/-- Auxiliary. -/
def delta (x y : Bool) := if x = y then none else some y
/-- Auxiliary. -/
def coeff {K : Type*} [Field K] : Option Bool → K
  | none => 0
  | some true => 1
  | some false => -1

/-- Auxiliary. -/
def embed {K : Type*} [Field K] (b : Body) (a : Axis) (j : ℕ) : K :=
  if valueAt b a j then 1 else 0

/-- Auxiliary. -/
def Record.symbol (r : Record) (b : Body) (w : Bool) : Alphabet := fun a =>
  if a.1 = r.dest.1 then delta (valueAt b a r.dest.2)
    (if a.2 then w else (w && r.bit b)) else none

/-- Paper: `lem:edits`.

[Final Version, Sparse edits, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
def Record.vector {K : Type*} [Field K] (r : Record) (σ : Alphabet) (a : Axis) (j : ℕ) : K :=
  if j = (if a.1 = r.dest.1 then r.dest.2 else 0) then coeff (σ a) else 0

/-- Paper: `lem:edits`.

[Final Version, Sparse edits, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem additive {K : Type*} [Field K] (r : Record) (b : Body) (w : Bool) :
    embed (K := K) (r.apply b w) = embed b + r.vector (r.symbol b w) := by
  have diff (x y : Bool) : (if y then (1:K) else 0) =
      (if x then 1 else 0) + coeff (delta x y) := by
    cases x <;> cases y <;> simp [delta,coeff]
  funext a j
  simp only [Pi.add_apply,embed,Record.symbol,Record.vector]
  by_cases ht : a.1 = r.dest.1
  · by_cases hj : j = r.dest.2
    · subst j
      simp only [ht,↓reduceIte]
      rw [← diff]
      cases w <;> cases h : a.2 <;> simp [Record.apply,valueAt,h,ht]
    · simp [ht,hj,valueAt,Record.apply]
  · simp [ht,coeff,valueAt,Record.apply]

/-- A fixed tuple of bits, with four address fields and a truth table.
Paper: `lem:tables`.

[Final Version, Frame tables, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
abbrev Record.Code (l : ℕ) :=
  let Slot := Bool × Bool × Word l
  Slot × Bool × (Bool → Slot) × (Bool → Bool → Bool) × Slot

/-- Auxiliary. -/
def addressBits (l : ℕ) : Option Address → Bool × Bool × Word l
  | none => (false,false,fun _ => false)
  | some (t,j) => (true,t,fun i => j.testBit i)

/-- Auxiliary. -/
def readAddress {l : ℕ} (a : Bool × Bool × Word l) : Option Address :=
  if a.1 then some (a.2.1, Nat.ofBits a.2.2) else none

/-- Auxiliary. -/
def Record.encode (l : ℕ) (r : Record) : Record.Code l :=
  (addressBits l (some r.dest),r.write,addressBits l ∘ r.arg,r.op,addressBits l r.cmp)

/-- Auxiliary. -/
def Record.parse {l : ℕ} (x : Record.Code l) : Record :=
  ⟨(readAddress x.1).getD (false,0), x.2.1, readAddress ∘ x.2.2.1, x.2.2.2.1,
    readAddress x.2.2.2.2⟩

lemma record_round {h : ℕ} {r : Record} (hr : r.Fits h) :
    Record.parse (r.encode (bitBound h)) = r := by
  have inv (a : Option Address) (ha : ∀ i ∈ a, i.2 < h) :
      readAddress (addressBits (bitBound h) a) = a := by
    rcases a with _ | ⟨t,j⟩
    · rfl
    · have hlt : j < 2 ^ bitBound h :=
        (ha _ rfl).trans_le ((Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _))
      simp [readAddress,addressBits,Nat.ofBits_testBit,Nat.mod_eq_of_lt hlt]
  have args : readAddress ∘ (addressBits (bitBound h) ∘ r.arg) = r.arg :=
    funext fun t => inv _ (hr.2.1 t)
  rw [Record.encode,Record.parse]
  dsimp only
  rw [args, inv _ hr.2.2, inv _ (by simpa using hr.1)]
  rfl

/-- Auxiliary. -/
def frameRecord (s : ℕ) := record I (frame I s).1 (frame I s).2

/-- Paper: `lem:tables`.

[Final Version, Frame tables, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
def table (s : Fin (4*height I)) := (frameRecord I s).encode (bitBound (height I))

/-- Paper: `lem:tables`.

[Final Version, Frame tables, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem table_spec :
    (∀ s, Record.parse (table I s) = frameRecord I s) ∧
    Fintype.card (Record.Code (bitBound (height I))) = 2 ^ (13+4*bitBound (height I)) ∧
    13+4*bitBound (height I) ≤ 73 * bitBound I.N := by
  refine ⟨fun s => record_round (record_fits I _ (frame_lt I s.isLt)),?_,?_⟩
  · simp [Record.Code,Word,pow_add,pow_mul]
    ring_nf
    rw [Nat.mul_comm (bitBound _) 4, pow_mul]
    rfl
  · have hh := address_log_bound (v := height I) (C := 12) (a := 0) I.two_le_N
      (by simpa using height_bound I)
    have := bitBound_pos I.N
    omega

/-- Paper: `lem:tables`.

[Final Version, Frame tables, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem table_action {v : Vertex} (h : Valid I v) (d : Bool) :
    ∃ s : Fin (4*height I), s.val = (if d then v.1 else dec I v.1) ∧
      let r := Record.parse (table I s)
      let w := if d then r.write else !r.write
      r.apply v.2 w = (proposal I d v).2 ∧ (r.accept v.2 w ↔ enabled I d v) := by
  let s := if d then v.1 else dec I v.1
  have hs : s < 4*height I := by
    unfold s; split
    · exact h.1
    · exact (cycles I h.1).2.1
  refine ⟨⟨s,hs⟩,rfl,?_⟩
  rw [table_spec I |>.1]
  exact record_spec I (frame I s).1 (frame I s).2 (action I s d) v.2

/-- Local constraints on a computed tape. Positions outside the stored
interval are blank by convention.
Paper: `lem:tables`.

[Final Version, Frame tables, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
def Conforms (d : Direction) (y : Word n) (k : ℕ) (T : Tape) :=
  (∀ j, (T (perm I d j)).2 = decide (j < k)) ∧
  ValidPrefix (step I d y) (ok I d y) k (fun j => (T (perm I d j)).1)

lemma conforms_iff (d : Direction) (y : Word n) {k : ℕ} (hk : k ≤ height I) (T : Tape) :
    Conforms I d y k T ↔ k ≤ cut I d y ∧ T = take I d k (run I d y) := by
  have he : (∃ w, ValidPrefix (step I d y) (ok I d y) k w) ↔ k ≤ cut I d y :=
    (prefix_iff I d y k).trans (pass_iff I d y hk)
  constructor
  · rintro ⟨ho,hv⟩
    refine ⟨he.mp ⟨_,hv⟩,?_⟩
    have hc := hv.eq_trunc (step_congr I d y)
    rw [template_run] at hc
    funext j
    have h₁ := congrFun hc (perm I d j)
    have h₂ := ho (perm I d j)
    simp only [perm_perm,trunc] at h₁ h₂
    exact Prod.ext (by simp [take,h₁,apply_ite]) (by simp [take,h₂,apply_ite])
  · rintro ⟨hl,rfl⟩
    obtain ⟨w,hw⟩ := he.mpr hl
    have hc := hw.eq_trunc (step_congr I d y)
    rw [template_run] at hc
    refine ⟨by intro j; simp [take,apply_ite],?_⟩
    rw [hc] at hw
    unfold trunc at hw
    simpa [take,apply_ite] using hw

/-- All occupied rules, blank cells and occupation indicators suffice for
validity. Copied cells need only one equality each.
Paper: `lem:tables`.

[Final Version, Frame tables, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
def Requirements (k : ℕ) (b : Body) :=
  let A := anchor p b
  Conforms I forward (input A) (height I) A ∧
    if computed p then Conforms I (order p) (parameter I p A) k (b (side p))
    else b (side p) = take I forward k (fun j => (A j).1)

/-- Paper: `lem:tables`.

[Final Version, Frame tables, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem requirements_iff {k : ℕ} (hk : k ≤ height I) (b : Body) :
    Requirements I p k b ↔ At I p k b := by
  have he (A : Tape) : Conforms I forward (input A) (height I) A ↔ Complete I A := by
    rw [conforms_iff I _ _ le_rfl,← (show cut I forward (input A) = height I ↔
      height I ≤ cut I forward (input A) from
      le_antisymm_iff.trans (and_iff_right (cut_le _ _ _))),completion]
    rfl
  simp only [Requirements,he,At,part,series,limit]
  cases p <;> simp [computed, order,hk,conforms_iff I _ _ hk]

end PcpForPpad.Macro
