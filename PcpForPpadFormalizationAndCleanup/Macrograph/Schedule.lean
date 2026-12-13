import PcpForPpadFormalizationAndCleanup.Macrograph.Transcript

namespace PcpForPpad.Macro
open Direction

/-- Auxiliary. False denotes A and true denotes B. -/
abbrev Body := Bool → Tape

/-- Paper: `def:macrograph`.

[Final Version, Cyclic macrograph, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
inductive Phase | fill | rebuild | copy | clear
  deriving DecidableEq
open Phase

/-- Auxiliary. -/
def side : Phase → Bool
  | fill | clear => true
  | _ => false

/-- Auxiliary. -/
def growing : Phase → Bool
  | fill | copy => true
  | _ => false

/-- Auxiliary. -/
def order : Phase → Direction
  | rebuild => reconstruction
  | _ => forward

/-- Auxiliary. -/
def computed : Phase → Bool
  | fill | rebuild => true
  | _ => false

variable {n : ℕ} (I : EOLCircuitInstance n) (p : Phase) (A : Tape) (b : Body)

/-- Auxiliary. -/
def parameter : Word n := if p = fill then output I A else input A

/-- Auxiliary. -/
def series : Stream :=
  if computed p then run I (order p) (parameter I p A) else fun j => (A j).1

/-- Auxiliary. -/
def limit := if computed p then cut I (order p) (parameter I p A) else height I

/-- Auxiliary. -/
def part (k : ℕ) := take I (order p) k (series I p A)

/-- Auxiliary. -/
def Complete (T : Tape) := I.toEOL.P (I.toEOL.S (input T)) = input T ∧ T = full I (input T)

/-- Auxiliary. -/
def anchor := b (!side p)

/-- Paper: `def:macrograph`.

[Final Version, Cyclic macrograph, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
def At (k : ℕ) (u : Body) :=
  Complete I (anchor p u) ∧ k ≤ limit I p (anchor p u) ∧ u (side p) = part I p (anchor p u) k

lemma full_complete (x : Word n) (h : I.toEOL.P (I.toEOL.S x) = x) :
    Complete I (full I x) := by simp [Complete,h]

lemma complete_ext {T : Tape} (h : Complete I T) :
    ∃ x, I.toEOL.P (I.toEOL.S x) = x ∧ T = full I x := ⟨_,h⟩

lemma copy_full {T : Tape} (h : Complete I T) :
    take I forward (height I) (fun j => (T j).1) = T := by
  obtain ⟨x,_,rfl⟩ := complete_ext I h
  funext j
  simp [take,full,perm]
  split_ifs <;> rfl

lemma join_full : At I fill (height I) b ↔ At I rebuild (height I) b := by
  have hf (u : Body) : At I fill (height I) u ↔ Complete I (u false) ∧
      I.toEOL.P (I.toEOL.S (output I (u false))) = output I (u false) ∧
      u true = full I (output I (u false)) := by
    change Complete I (u false) ∧ height I ≤ cut I forward (output I (u false)) ∧ _ ↔ _
    rw [← (show cut I forward (output I (u false)) = height I ↔
      height I ≤ cut I forward (output I (u false)) from
      le_antisymm_iff.trans (and_iff_right (cut_le _ _ _))), completion]
    rfl
  have hr (u : Body) : At I rebuild (height I) u ↔ Complete I (u true) ∧
      I.toEOL.S (I.toEOL.P (input (u true))) = input (u true) ∧
      u false = full I (I.toEOL.P (input (u true))) := by
    let y : Word n := input (u true)
    change Complete I (u true) ∧ height I ≤ cut I reconstruction y ∧
      u false = take I reconstruction (height I) (run I reconstruction y) ↔ _
    rw [← (show cut I reconstruction y = height I ↔ height I ≤ cut I reconstruction y from
      le_antisymm_iff.trans (and_iff_right (cut_le _ _ _))), completion]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro h
    rw [reconstruction_full I y h]
  rw [hf,hr]
  constructor
  · rintro ⟨ha,hb,e⟩
    obtain ⟨x,hx,ea⟩ := complete_ext I ha
    rw [ea,output_full] at e hb
    rw [e,ea,input_full,hx]
    exact ⟨full_complete I _ hb,rfl,rfl⟩
  · rintro ⟨hb,ha,e⟩
    obtain ⟨y,hy,eb⟩ := complete_ext I hb
    rw [eb,input_full] at ha e
    rw [e,eb,output_full,ha]
    exact ⟨full_complete I _ (by rw [ha]),hy,rfl⟩

/-- Auxiliary. -/
def following : Phase → Phase
  | fill => rebuild
  | rebuild => copy
  | copy => clear
  | clear => fill

/-- Paper: `lem:boundary`.

[Final Version, Boundary agreement, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
theorem boundary : At I p (if growing p then height I else 0) b ↔
    At I (following p) (if growing p then height I else 0) b := by
  cases p with
  | fill => exact join_full I b
  | rebuild | clear =>
    have empty (d : Direction) (v : Stream) : take I d 0 v = fun _ => (false,false) := by
      funext j; simp [take]
    simp [At,anchor,side,growing,following,part,empty]
  | copy =>
    simp only [At,anchor,side,growing,following,part,series,computed,order,limit,
      Bool.not_false,Bool.not_true, Bool.false_eq_true,↓reduceIte,le_refl,true_and]
    constructor
    · rintro ⟨h,e⟩
      rw [copy_full I h] at e
      rw [e]
      exact ⟨h,(copy_full I h).symm⟩
    · rintro ⟨h,e⟩
      rw [copy_full I h] at e
      rw [e]
      exact ⟨h,(copy_full I h).symm⟩

/-- Auxiliary. -/
def site (k : ℕ) := perm I (order p) k

/-- Auxiliary. -/
def read (k : ℕ) (u : Body) :=
  if computed p then step I (order p) (parameter I p (anchor p u)) k
    (fun j => (u (side p) (site I p j)).1)
  else (anchor p u k).1

/-- Auxiliary. -/
def cell (k : ℕ) (write : Bool) (u : Body) : Bool × Bool :=
  if write then (read I p k u,true) else (false,false)

/-- Paper: `def:macrograph`.

[Final Version, Cyclic macrograph, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
def edit (k : ℕ) (write : Bool) (u : Body) : Body :=
  Function.update u (side p) (Function.update (u (side p)) (site I p k) (cell I p k write u))

/-- The comparison is made on the proposed value, before deciding whether
the edge exists.
Paper: `def:macrograph`.

[Final Version, Cyclic macrograph, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
def Flag (k : ℕ) (write : Bool) (u : Body) :=
  write = true → computed p = true →
    check I (order p) (parameter I p (anchor p u)) k (read I p k u)

@[simp] lemma anchor_edit (k : ℕ) (w : Bool) :
    anchor p (edit I p k w b) = anchor p b := by simp [anchor, edit]

lemma prescribed {k : ℕ} (e : b (side p) = part I p (anchor p b) k) :
    read I p k b = series I p (anchor p b) k := by
  unfold read series
  split
  · rw [← run_step]
    apply step_congr
    intro i hi
    simp [part,take,site,series, *]
  · rfl

lemma flag_iff {k : ℕ} (hk : k < height I) (h : At I p k b) :
    Flag I p k true b ↔ k+1 ≤ limit I p (anchor p b) := by
  rw [Flag, prescribed I p b h.2.2]
  unfold limit series
  split <;> rename_i hp
  · let d := order p
    let y := parameter I p (anchor p b)
    have h₀ : Pass I d y k := (pass_iff I d y hk.le).mpr (by simpa [limit,hp] using h.2.1)
    rw [← pass_iff I _ _ hk]
    simp only [hp,true_implies,check]
    constructor
    · intro he i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | heq
      · exact h₀ i hl
      · exact (output_value I d y i).symm.trans (by rw [heq]; exact he _ heq)
    · rintro he i heq
      rw [← heq, output_value]
      exact he i (by omega)
  · simp [hp,hk]

/-- Auxiliary. -/
def before (w : Bool) (k : ℕ) := if w then k else k+1

lemma updated {k : ℕ} (w : Bool) (h : b (side p) = part I p (anchor p b) (before w k)) :
    edit I p k w b (side p) = part I p (anchor p b) (before (!w) k) := by
  rw [edit,Function.update_self]
  funext j
  have eq : j = site I p k ↔ perm I (order p) j = k := by
    constructor
    · rintro rfl; simp [site]
    · intro e; rw [site,← e,perm_perm]
  simp only [Function.update_apply, eq]
  cases w
  · rw [h]
    simp only [cell,before,part,take,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> first | rfl | omega
  · have hr := prescribed I p b (k := k) h
    rw [h]
    simp only [cell,before,part,take,Bool.not_true,Bool.false_eq_true,hr,↓reduceIte]
    split_ifs <;> first | rfl | omega | congr 2; omega

/-- Both directions of all four frames use the same cancellation proof.
Paper: `lem:reciprocity`.

[Final Version, Reciprocal edges, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem transition {k : ℕ} (hk : k < height I) (w : Bool) (h : At I p (before w k) b) :
    (At I p (before (!w) k) (edit I p k w b) ↔ Flag I p k w b) ∧
    edit I p k (!w) (edit I p k w b) = b := by
  have e := updated I p b w h.2.2
  constructor
  · rw [At,anchor_edit,e,and_iff_right h.1,and_iff_left rfl]
    cases w
    · have : k+1 ≤ limit I p (anchor p b) := h.2.1
      simp [before,Flag]; omega
    · exact (flag_iff I p b hk h).symm
  · funext t
    by_cases ht : t = side p
    · rw [ht,updated I p _ (!w) (by rw [anchor_edit]; exact e), anchor_edit,
        Bool.not_not, ← h.2.2]
    · simp [edit,ht]

/-- The frame stores the shorter length, even when the forward step erases.
Paper: `def:macrograph`.

[Final Version, Cyclic macrograph, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
def frame (s : ℕ) : Phase × ℕ :=
  let h := height I
  if s < h then (fill,s)
  else if s < 2*h then (rebuild,2*h-s-1)
  else if s < 3*h then (copy,s-2*h)
  else (clear,4*h-s-1)

/-- Auxiliary. -/
def inc (s : ℕ) := if s+1 < 4*height I then s+1 else 0
/-- Auxiliary. -/
def dec (s : ℕ) := if s = 0 then 4*height I-1 else s-1

/-- Auxiliary. -/
def Here (s : ℕ) (u : Body) :=
  let f := frame I s
  At I f.1 (before (growing f.1) f.2) u

lemma frame_lt {s : ℕ} (hs : s < 4*height I) : (frame I s).2 < height I := by
  unfold frame; dsimp only; split_ifs <;> simp only <;> omega

lemma after_frame {s : ℕ} (hs : s < 4*height I) :
    Here I (inc I s) b ↔
      At I (frame I s).1 (before (!(growing (frame I s).1)) (frame I s).2) b := by
  have hh := height_pos I
  have h₁ : At I rebuild (height I) b ↔ At I fill (height I) b := (boundary I fill b).symm
  have h₂ : At I copy 0 b ↔ At I rebuild 0 b := (boundary I rebuild b).symm
  have h₃ : At I clear (height I) b ↔ At I copy (height I) b := (boundary I copy b).symm
  have h₄ : At I fill 0 b ↔ At I clear 0 b := (boundary I clear b).symm
  simp only [Here, frame, inc]
  split_ifs <;> try omega
  all_goals simp only [growing,before,Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte]
  all_goals first | apply iff_of_eq; congr 1; omega |
    convert h₁ using 2 <;> omega | convert h₂ using 2 <;> omega |
    convert h₃ using 2 <;> omega | convert h₄ using 2;  omega

lemma cycles {s : ℕ} (hs : s < 4*height I) :
    inc I s < 4*height I ∧ dec I s < 4*height I ∧
    inc I (dec I s) = s ∧ dec I (inc I s) = s ∧ inc I s ≠ s := by
  unfold inc dec
  split_ifs <;> first | contradiction | omega

/-- Auxiliary. -/
abbrev Vertex := ℕ × Body

/-- Paper: `def:macrograph`.

[Final Version, Cyclic macrograph, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
def Valid (v : Vertex) := v.1 < 4*height I ∧ Here I v.1 v.2

/-- Auxiliary. -/
def action (s : ℕ) (dir : Bool) :=
  let f := frame I s
  if dir then growing f.1 else !growing f.1

/-- Paper: `def:macrograph`.

[Final Version, Cyclic macrograph, p. 13](../../paper/PCP-for-PPAD-final.pdf#page=13) -/
def proposal (dir : Bool) (v : Vertex) : Vertex :=
  let s := if dir then v.1 else dec I v.1
  let f := frame I s
  (if dir then inc I s else s, edit I f.1 f.2 (action I s dir) v.2)

/-- Auxiliary. -/
def enabled (dir : Bool) (v : Vertex) : Prop :=
  let s := if dir then v.1 else dec I v.1
  let f := frame I s
  Flag I f.1 f.2 (action I s dir) v.2

/-- Paper: `lem:reciprocity`.

[Final Version, Reciprocal edges, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem local_edges (dir : Bool) {v : Vertex} (h : Valid I v) :
    (Valid I (proposal I dir v) ↔ enabled I dir v) ∧
    proposal I (!dir) (proposal I dir v) = v := by
  obtain ⟨s,u⟩ := v
  obtain ⟨hs,hu⟩ := h
  change s < _ at hs
  obtain ⟨hi,hd,hid,hdi,_⟩ := cycles I hs
  cases dir
  · have hh := (after_frame I u hd).mp (by rwa [hid])
    obtain ⟨he,hc⟩ := transition I _ _ (frame_lt I hd) _ hh
    rw [Bool.not_not] at he hc
    simp only [Valid, proposal, enabled, action, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, hid, hd, true_and,hc,and_true]
    exact he
  · obtain ⟨he,hc⟩ := transition I _ _ (frame_lt I hs) _ (show Here I s u from hu)
    simp only [Valid, proposal, enabled, action, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hdi, hi, true_and, hc, and_true]
    exact (after_frame I _ hs).trans he

/-- Paper: `lem:reciprocity`.

[Final Version, Reciprocal edges, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem reciprocity {u v : Vertex} (hu : Valid I u) (hv : Valid I v) :
    proposal I true u = v ↔ proposal I false v = u := by
  constructor
  · rintro rfl; exact (local_edges I true hu).2
  · rintro rfl; exact (local_edges I false hv).2

lemma failure_phase {v : Vertex} (h : Valid I v) (dir : Bool) (hf : ¬enabled I dir v) :
    if dir then v.1 < height I else height I < v.1 ∧ v.1 ≤ 2*height I := by
  have hh := height_pos I
  have hs := h.1
  cases dir <;> simp only [enabled, Flag, action, Bool.false_eq_true,↓reduceIte,
    frame,dec] at hf ⊢
  all_goals split_ifs at hf <;> simp [computed,growing] at hf <;> omega

/-- Paper: `lem:reciprocity`.

[Final Version, Reciprocal edges, p. 14](../../paper/PCP-for-PPAD-final.pdf#page=14) -/
theorem no_isolated {v : Vertex} (h : Valid I v) : enabled I true v ∨ enabled I false v := by
  by_contra! e
  have ht : v.1 < height I := failure_phase I h true e.1
  have hl : height I < v.1 ∧ _ := failure_phase I h false e.2
  omega

/-- Auxiliary. -/
def source : Vertex :=
  let k := cut I reconstruction 0
  let B := full I 0
  (2*height I-k,fun t => if t then B else part I rebuild B k)

lemma reverse_at {s : ℕ} (hs : height I < s) (hu : s ≤ 2*height I) :
    (Here I s b ↔ At I rebuild (2*height I-s) b) ∧
    (enabled I false (s,b) ↔ Flag I rebuild (2*height I-s) true b) := by
  have hd : dec I s = s-1 := by unfold dec; split <;> omega
  have hf : frame I (s-1) = (rebuild,2*height I-s) := by
    simp [frame,show ¬s-1 < height I by omega,show s-1 < 2*height I by omega]
    omega
  have hi : inc I (s-1) = s := by unfold inc; split <;> omega
  have ha := after_frame I b (show s-1 < 4*height I by omega)
  rw [hi,hf] at ha
  exact ⟨ha, by simp [enabled,action,hd,hf,growing]⟩

/-- Paper: `lem:macrograph`.

[Final Version, Macrograph endpoints, p. 4](../../paper/PCP-for-PPAD-final.pdf#page=4) -/
theorem source_spec (hp : I.Promise) :
    Valid I (source I) ∧ ¬enabled I false (source I) ∧ enabled I true (source I) := by
  obtain ⟨hf,hr⟩ := I.toEOL.source_is_exception hp
  let k := cut I reconstruction 0
  have hk : k < height I :=
    lt_of_le_of_ne (cut_le _ _ _) (fun e => hr ((completion I reconstruction 0).mp e))
  let s := 2*height I-k
  let u := (source I).2
  have hs : height I < s := by unfold s; omega
  obtain ⟨ha,he⟩ := reverse_at I u hs (by unfold s; omega)
  rw [show 2*height I-s = k by unfold s; omega] at ha he
  have e : limit I rebuild (anchor rebuild u) = k := by
    simp [source, u, anchor, side, limit, computed, order, parameter, k]
  have hv : At I rebuild k u :=
    ⟨full_complete I _ hf, e.ge, rfl⟩
  have valid : Valid I (source I) := ⟨show s < _ by unfold s; omega,ha.mpr hv⟩
  have hn : ¬enabled I false (source I) := fun h => by
    have := (flag_iff I rebuild u hk hv).mp (he.mp h)
    omega
  exact ⟨valid,hn,(no_isolated I valid).resolve_right hn⟩

/-- Auxiliary. -/
def decode (v : Vertex) : Word n :=
  if v.1 < height I then output I (v.2 false) else input (v.2 true)

/-- Paper: `lem:macrograph`.

[Final Version, Macrograph endpoints, p. 4](../../paper/PCP-for-PPAD-final.pdf#page=4) -/
theorem endpoint (hp : I.Promise) {v : Vertex} (h : Valid I v) (hne : v ≠ source I)
    (miss : ¬enabled I false v ∨ ¬enabled I true v) : I.IsSolution (decode I v) := by
  obtain ⟨s,u⟩ := v
  rcases miss with hm | hm
  · have hs : height I < s ∧ s ≤ 2*height I := failure_phase I h false hm
    obtain ⟨ha,he⟩ := reverse_at I u hs.1 hs.2
    have hv := ha.mp h.2
    have ht : 2*height I-s < height I := by omega
    have hn := mt ((flag_iff I rebuild u ht hv).mpr) (mt he.mpr hm)
    have hc : limit I rebuild (anchor rebuild u) = 2*height I-s := by
      have := hv.2.1; omega
    change cut I reconstruction (input (u true)) = _ at hc
    rw [decode, ite_eq_right (show ¬(s,u).1 < height I from not_lt.mpr hs.1.le)]
    apply I.toEOL.missing_predecessor_solution
    · intro h0
      apply hne
      change input (u true) = (0 : Word n) at h0
      have eb : u true = full I 0 := hv.1.2.trans (congrArg (full I) h0)
      rw [h0] at hc
      apply Prod.ext
      · change s = 2*height I - cut I reconstruction 0
        omega
      · funext t
        cases t
        · change u false = part I rebuild (full I 0) (cut I reconstruction 0)
          rw [hc,← eb]
          exact hv.2.2
        · exact eb
    · exact fun e => (ne_of_lt ht) (hc.symm.trans ((completion I reconstruction _).mpr e))
  · have hs : s < height I := failure_phase I h true hm
    have hv : At I fill s u := by
      simpa [Here,frame,hs,before,growing] using (show Here I s u from h.2)
    have he : ¬ Flag I fill s true u := by simpa [enabled,action,frame,hs,growing] using hm
    have hn := mt (flag_iff I fill u hs hv).mpr he
    change ¬s+1 ≤ cut I forward (output I (u false)) at hn
    obtain ⟨x,hx,ea⟩ := complete_ext I hv.1
    change u false = _ at ea
    rw [ea,output_full] at hn
    simp only [decode,hs,↓reduceIte,ea,output_full]
    apply I.toEOL.missing_successor_solution hp hx
    intro e
    exact hn (((completion I forward _).mpr e).symm ▸ hs)

end PcpForPpad.Macro
