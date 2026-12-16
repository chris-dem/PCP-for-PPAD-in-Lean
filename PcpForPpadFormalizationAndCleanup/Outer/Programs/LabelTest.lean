import PcpForPpadFormalizationAndCleanup.Outer.Programs.FrameRows
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Padding

namespace PcpForPpad.Outer.Program.Test
open Macro Walk Finset
noncomputable section

variable {n ℓ m : ℕ} (I : EOLCircuitInstance n)

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem repack (w : Word (bits I)) : pack I (Macro.unpack I w) = w := by
  funext i
  cases i using Fin.addCases with
  | left i => simp [pack,Macro.unpack]
  | right j =>
    cases j using Fin.addCases with
    | left j | right j =>
      cases j using Fin.addCases <;>
        simp only [pack,Fin.append_right,Fin.append_left,tapeBits] <;> simp [Macro.unpack,parseTape]

/-- Auxiliary. -/
def rowOrder : Address (tapeLog I) ≃ Fin (height I) :=
  digit.trans (finCongr (tape_padding I (C := 2) le_rfl).1.symm)

/-- Auxiliary. -/
abbrev Tag := Bool × Fin 3

/-- Auxiliary. -/
def rowsFor (w : Word (bits I)) (u : Tag) :=
  let v := Macro.unpack I w
  let f := frame I v.1
  if u.1 then batch I f.1 (before (growing f.1) f.2) v.2 (rowOrder I) u.2
  else batch I .fill (height I) (selfBody I (anchor f.1 v.2)) (rowOrder I) u.2

variable {K : Type} [Field K] (ω : K) (w : Word (bits I))

/-- Auxiliary. -/
def residuals (u : Tag) :=
  remainder ω (fun _ => 1) (fun _ => univ) (arrays K (rowsFor I w u))

lemma range (w : Word (bits I)) : (Macro.unpack I w).1 < 4*height I := by
  have he : 4*height I = 2^(tapeLog I+2) := by
    rw [(tape_padding I (C := 2) le_rfl).1,pow_add,mul_comm]
    rfl
  have hu : (Macro.unpack I w).1 < 2^Macro.width I := Nat.ofBits_lt_two_pow _
  rwa [Macro.width,he,Nat.clog_pow _ _ (by decide),← he] at hu

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem valid (h : IsPrimitiveRoot ω (2^tapeLog I)) (h2 : (2:K) ≠ 0) :
    (graph I).valid w ↔ ∀ u, residuals I ω w u = 0 := by
  let v := Macro.unpack I w
  let f := frame I v.1
  have hs : v.1 < 4*height I := range I w
  have hk : before (growing f.1) f.2 ≤ height I := by
    have : f.2 < height I := frame_lt I hs
    unfold before
    split <;> omega
  have hb (t) : Bounded (height I) (v.2 t) := by
    intro j hj
    cases t <;> simp [v,Macro.unpack,parseTape,not_lt.mpr hj]
  change validBit I w ↔ _
  rw [validBit_iff,repack,and_iff_right rfl,Valid,and_iff_right hs]
  apply (frame_exact K I f.1 _ v.2 (rowOrder I) ω h h2 hk hb).symm.trans
  exact ⟨fun ⟨a,b⟩ ⟨s,j⟩ => by cases s; exact a j; exact b j,
    fun ht => ⟨fun j => ht (false,j),fun j => ht (true,j)⟩⟩

variable {G D : Type} [Fintype G] [Fintype D] [Nonempty G] [Nonempty D]
  {P : Walk G D} {B : Bool → LocalCode D K} {J : Set D}
  {W : D → (Unit → K) ≃ₗ[K] (Unit → K)} {l δ : ℝ}

/-- The six remainders are checked in parallel. There is no loss proportional
to the height of the tape.
Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem invalid_gap (h : IsPrimitiveRoot ω (2^tapeLog I)) (h2 : (2:K) ≠ 0)
    (idx : G → Fin (2^m)) (hs : Function.Surjective idx) (hm : tapeLog I ≤ m)
    (hp : P.Contracts l) (hl : 0 ≤ l) (hd : ∀ b, Separated (B b).valid δ)
    (hj : J.Nonempty) (x : Tag → Line G D Unit K) (y : Line G D Unit K)
    (hx : ∀ u, Certifies P W B J (x u) (fun k _ => (residuals I ω w u).coeff (idx k).val))
    (hy : Certifies P W B J y 0) (bad : ¬(graph I).valid w) :
    (δ-l)/4 ≤ density {k | ∃ u, k ∈ failed (x u) y} := by
  obtain ⟨u,hu⟩ := not_forall.mp (mt (valid I ω w h h2).mpr bad)
  have he := not_forall.mp (mt (rows ω (fun _ => 1) (fun _ => univ)
    (arrays K (rowsFor I w u)) h h2).mpr hu)
  exact (row_gap _ _ _ _ h h2 idx hs hm hp hl hd hj (hx u) hy he).trans
    (density_mono fun _ hk => ⟨u,hk⟩)

end
end PcpForPpad.Outer.Program.Test
