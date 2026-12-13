import PcpForPpadFormalizationAndCleanup.Macrograph.Schedule
import PcpForPpadFormalizationAndCleanup.Interfaces.Contracts

namespace PcpForPpad.Macro
open Direction
variable {n : ℕ} (I : EOLCircuitInstance n)

/-- Auxiliary. -/
def width := Nat.clog 2 (4*height I)
/-- Auxiliary. -/
def bits := width I + ((height I+height I)+(height I+height I))

/-- Paper: `lem:labels`.

[Final Version, Finite vertex labels, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem label_size : bits I = 4*height I + Nat.clog 2 (4*height I) ∧ bits I ≤ 96*I.N := by
  have hh := height_bound I
  have hw : width I ≤ 4*height I :=
    Nat.clog_le_of_le_pow (4*height I).lt_two_pow_self.le
  unfold bits width at *
  omega

/-- Auxiliary. -/
def tapeBits (h : ℕ) (T : Tape) : Word (h+h) :=
  Fin.append (fun j => (T j).1) (fun j => (T j).2)

/-- Auxiliary. -/
def parseTape {h : ℕ} (x : Word (h+h)) : Tape := fun j =>
  if hj : j < h then (x (Fin.castAdd h ⟨j,hj⟩), x (Fin.natAdd h ⟨j,hj⟩)) else (false,false)

/-- Auxiliary. -/
def Bounded (h : ℕ) (T : Tape) := ∀ j, h ≤ j → T j = (false,false)

lemma tape_round {h : ℕ} {T : Tape} (ht : Bounded h T) : parseTape (tapeBits h T) = T := by
  funext j
  unfold parseTape
  split
  · rw [tapeBits,Fin.append_left,Fin.append_right]
  · exact (ht j (by omega)).symm

/-- Paper: `lem:labels`.

[Final Version, Finite vertex labels, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
def pack (v : Vertex) : Word (bits I) :=
  Fin.append (fun i : Fin (width I) => v.1.testBit i)
    (Fin.append (tapeBits (height I) (v.2 false)) (tapeBits (height I) (v.2 true)))

/-- Auxiliary. -/
def unpack (w : Word (bits I)) : Vertex :=
  let h := height I
  let body := fun i : Fin ((h+h)+(h+h)) => w (Fin.natAdd (width I) i)
  (Nat.ofBits (fun i : Fin (width I) => w (Fin.castAdd ((h+h)+(h+h)) i)),
    fun t => if t then parseTape (h := h) (fun i => body (Fin.natAdd (h+h) i))
      else parseTape (h := h) (fun i => body (Fin.castAdd (h+h) i)))

lemma bounded_take (d : Direction) (v : Stream) {k : ℕ} (hk : k ≤ height I) :
    Bounded (height I) (take I d k v) := by
  intro j hj
  have ht := (perm_lt I d j).not.mpr (not_lt.mpr hj)
  simp [take,show ¬perm I d j < k by omega]

lemma limit_le (p : Phase) (T : Tape) : limit I p T ≤ height I := by
  unfold limit; split
  · exact cut_le _ _ _
  · exact le_rfl

lemma bounded_body {v : Vertex} (hv : Valid I v) (t : Bool) : Bounded (height I) (v.2 t) := by
  let p := (frame I v.1).1
  let k := before (growing p) (frame I v.1).2
  have h : At I p k v.2 := hv.2
  by_cases e : t = side p
  · rw [e,h.2.2]
    exact bounded_take I _ _ (h.2.1.trans (limit_le I _ _))
  · have he : t = !side p := by cases t <;> cases hs : side p <;> simp_all
    rw [he,show v.2 (!side p) = anchor p v.2 from rfl,h.1.2]
    exact bounded_take I _ _ le_rfl

/-- Paper: `lem:labels`.

[Final Version, Finite vertex labels, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem unpack_pack {v : Vertex} (hv : Valid I v) : unpack I (pack I v) = v := by
  apply Prod.ext
  · have hs : v.1 < 2 ^ width I := hv.1.trans_le (Nat.le_pow_clog (by decide) _)
    simp [pack,unpack,Nat.ofBits_testBit,Nat.mod_eq_of_lt hs]
  · funext t
    cases t <;> simp only [unpack,pack,Fin.append_left,Fin.append_right,Bool.false_eq_true,↓reduceIte] <;>
      exact tape_round (bounded_body I hv _)

/-- Auxiliary. -/
def agrees (h : ℕ) (A B : Tape) := ∀ j : Fin h, A j = B j

lemma agrees_iff {h : ℕ} {A B : Tape} (ha : Bounded h A) (hb : Bounded h B) :
    agrees h A B ↔ A = B := by
  constructor
  · intro hm
    funext j
    by_cases hj : j < h
    · exact hm ⟨j,hj⟩
    · rw [ha j (by omega),hb j (by omega)]
  · rintro rfl _; rfl

/-- Auxiliary. -/
def validBit (w : Word (bits I)) : Bool :=
  let v := unpack I w
  let f := frame I v.1
  let p := f.1
  let k := before (growing p) f.2
  let A := anchor p v.2
  decide (pack I v = w ∧ v.1 < 4*height I ∧
    I.toEOL.P (I.toEOL.S (input A)) = input A ∧
    (∀ j : Fin (height I), A j = full I (input A) j) ∧
    k ≤ limit I p A ∧ (∀ j : Fin (height I), v.2 (side p) j = part I p A k j))

lemma validBit_iff (w : Word (bits I)) :
    validBit I w ↔ pack I (unpack I w) = w ∧ Valid I (unpack I w) := by
  have hb (t : Bool) : Bounded (height I) ((unpack I w).2 t) := by
    intro j hj
    cases t <;> simp [unpack,parseTape,not_lt.mpr hj]
  let v := unpack I w
  let f := frame I v.1
  let p := f.1
  let k := before (growing p) f.2
  let A := anchor p v.2
  have ha : agrees (height I) A (full I (input A)) ↔ A = full I (input A) :=
    agrees_iff (hb _) (bounded_take I _ _ le_rfl)
  simp only [validBit,decide_eq_true_eq]
  change (_ ∧ _ ∧ _ ∧ agrees (height I) A (full I (input A)) ∧ k ≤ limit I p A ∧
    agrees (height I) (v.2 (side p)) (part I p A k)) ↔ _ ∧ _ ∧ At I p k v.2
  rw [ha,At,Complete,and_assoc]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro hk
  exact agrees_iff (hb _) (bounded_take I _ _ (hk.trans (limit_le I p A)))

/-- Auxiliary. -/
def flagBit (dir : Bool) (v : Vertex) : Bool := by
  exact @decide (enabled I dir v) (by unfold enabled Flag check; infer_instance)

/-- Auxiliary. -/
def neighbor (dir : Bool) (w : Word (bits I)) : Option (Word (bits I)) :=
  let v := unpack I w
  if flagBit I dir v then some (pack I (proposal I dir v)) else none

/-- Paper: `lem:labels`.

[Final Version, Finite vertex labels, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
def graph : PathData (bits I) :=
  ⟨validBit I,pack I (source I),neighbor I false,neighbor I true⟩

lemma valid_pack {v : Vertex} (h : Valid I v) : validBit I (pack I v) := by
  rw [validBit_iff, unpack_pack I h]; exact ⟨rfl,h⟩

lemma neighbor_none (d : Bool) (x : Word (bits I)) :
    neighbor I d x = none ↔ ¬enabled I d (unpack I x) := by
  unfold neighbor
  dsimp only
  split <;> simp_all [flagBit]

lemma neighbor_some (d : Bool) (x y : Word (bits I)) :
    neighbor I d x = some y ↔
      enabled I d (unpack I x) ∧ pack I (proposal I d (unpack I x)) = y := by
  unfold neighbor
  dsimp only
  split <;> rename_i h <;> simp [flagBit] at h <;> simp [h]

lemma follow {x y : Word (bits I)} (d : Bool) (hx : validBit I x)
    (h : neighbor I d x = some y) : validBit I y ∧ neighbor I (!d) y = some x := by
  obtain ⟨he,hv⟩ := (validBit_iff I x).mp hx
  obtain ⟨hok,rfl⟩ := (neighbor_some I d x y).mp h
  obtain ⟨hh,hc⟩ := local_edges I d hv
  have hy := hh.mpr hok
  have hr := (local_edges I (!d) hy).1.mp (by rwa [hc])
  exact ⟨valid_pack I hy,by rw [neighbor_some,unpack_pack I hy,hc,he]; exact ⟨hr,rfl⟩⟩

/-- Paper: `lem:labels`.

[Final Version, Finite vertex labels, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem paths (hp : I.Promise) : PathLaws (graph I) := by
  obtain ⟨hv,hn,hs⟩ := source_spec I hp
  have mk {k : ℕ} (f : Word k → Bool) (x : Word k) (g : Bool → Word k → Option (Word k))
      (h₁ : f x) (h₂ : g false x = none) (h₃ : (g true x).isSome)
      (h₄ : ∀ {a b} d, f a → g d a = some b → f b ∧ g (!d) b = some a) :
      PathLaws ⟨f,x,g false,g true⟩ :=
    ⟨h₁,h₂,h₃,fun _ _ => h₄ true,fun _ _ => h₄ false⟩
  refine mk (validBit I) (pack I (source I)) (neighbor I) (valid_pack I hv) ?_ ?_ (follow I)
  · rw [neighbor_none,unpack_pack I hv]; exact hn
  · rw [Option.isSome_iff_ne_none,ne_eq,neighbor_none,unpack_pack I hv]
    exact not_not.mpr hs

/-- Paper: `lem:labels`.

[Final Version, Finite vertex labels, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem extract_solution (hp : I.Promise) (x : Word (bits I)) (hx : (graph I).endpoint x) :
    I.IsSolution (decode I (unpack I x)) := by
  obtain ⟨he,hv⟩ := (validBit_iff I _).mp hx.1
  apply endpoint I hp hv
  · intro h
    exact hx.2.1 (he.symm.trans (congrArg (pack I) h))
  · exact hx.2.2.imp (neighbor_none I false _).mp (neighbor_none I true _).mp

/-- Paper: `lem:labels`.

[Final Version, Finite vertex labels, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem degrees (x : Word (bits I)) (hx : (graph I).valid x) :
    (graph I).next x ≠ some x ∧ ((graph I).next x ≠ none ∨ (graph I).prev x ≠ none) ∧
    ∀ a b, (graph I).valid a → (graph I).valid b →
      (graph I).next a = some x → (graph I).next b = some x → a = b := by
  obtain ⟨he,hv⟩ := (validBit_iff I _).mp hx
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨hok,heq⟩ := (neighbor_some I true x x).mp h
    have hv' := (local_edges I true hv).1.mpr hok
    have e := (unpack_pack I hv').symm.trans (congrArg (unpack I) heq)
    exact (cycles I hv.1).2.2.2.2 (congrArg Prod.fst e)
  · simpa only [graph, ne_eq, neighbor_none, not_not] using no_isolated I hv
  · intro a b ha hb h₁ h₂
    exact Option.some.inj ((follow I true ha h₁).2.symm.trans (follow I true hb h₂).2)

end PcpForPpad.Macro
