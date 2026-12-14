import PcpForPpadFormalizationAndCleanup.Geometry.Readout

namespace PcpForPpad
namespace Geo
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι]
variable {k : ℕ} {g : PathData k} {E : Word k → ι → Bool} {d : ℝ}
open Kind
open Leg
variable {a τ : ℝ} {e f l m : Leg k} {t s : ℝ}
variable {p q : Frame ι} {x y : Base ι}

variable {m n L b : ℕ} {η ε : ℝ}

/-- The entire transcript is available before numerical selection.
Paper: `lem:estimator`.

[Final Version, Dyadic output, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
structure Table (m L : ℕ) where
  flags : Flags
  row : Option (Fin m) → Row L

namespace Table

/-- Auxiliary. -/
def scores (T : Table m L) (a : ℝ) (j : Index n) :=
  𝔼 i : Fin m, (T.row (some i)).cost a j

/-- Auxiliary. -/
def level (T : Table m L) := 𝔼 i : Fin m, (T.row (some i)).value 3

/-- Auxiliary. -/
def pick (T : Table m L) (a : ℝ) (n : ℕ) : Index n :=
  let f := T.flags
  select (f.accepts false && f.next₀) (f.accepts true && f.prev₁)
    (f.accepts false && f.next₀ && f.prev₀) (T.scores a)

/-- Auxiliary. -/
def raw (T : Table m L) (a τ : ℝ) (n : ℕ) (k : Fin 4) :=
  let j := T.pick a n
  let r := T.row none
  let p := localFrame a r.bits j
  component τ ![T.scores a j,T.level,r.value k,r.public k,p.1 (k,()),p.2 (k,())]

/-- Auxiliary. -/
def limit (τ : ℝ) := (bound τ : ℝ) - 1

/-- Paper: `lem:estimator`.

[Final Version, Dyadic output, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
def estimate (T : Table m L) (a τ : ℝ) (n b : ℕ) (k : Fin 4) :=
  roundMesh (2^b) (clipR (-(limit τ)) (limit τ) (T.raw a τ n k))

lemma limit_pos (τ : ℝ) : 0 ≤ limit τ := by simp [limit,bound]

/-- Paper: `lem:estimator`.

[Final Version, Dyadic output, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem total (T : Table m L) (a τ : ℝ) (n b : ℕ) (k : Fin 4) :
    |T.estimate a τ n b k| ≤ (bound τ : ℝ) ∧
    ∃ z : ℤ, T.estimate a τ n b k = z / (2:ℝ)^b := by
  let y := clipR (-(limit τ)) (limit τ) (T.raw a τ n k)
  have hy : |y| ≤ limit τ := by
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith [limit_pos τ]) (min_le_left _ _)⟩
  have hh := abs_roundMesh_sub_le (q := 2^b) (by positivity) y
  have hp : (1:ℝ) ≤ ((2^b : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ (2:ℕ)^b by exact Nat.one_le_pow b 2 (by decide))
  have hq : 1 / (2*((2^b : ℕ):ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  constructor
  · change |roundMesh (2^b) y| ≤ _
    have ht := abs_sub_abs_le_abs_sub (roundMesh (2^b) y) y
    unfold limit at hy
    linarith
  · unfold estimate roundMesh
    exact ⟨_,by push_cast; rfl⟩

lemma rounded {T : Table m L} {k : Fin 4} {v : ℝ} (hv : |v| ≤ limit τ)
    (ht : |T.raw a τ n k - v| < ε) (hb : 1 / (2*(2:ℝ)^b) ≤ ε) :
    |T.estimate a τ n b k - v| ≤ 2*ε := by
  let y := clipR (-(limit τ)) (limit τ) (T.raw a τ n k)
  have hc : |y-v| ≤ |T.raw a τ n k-v| := by
    have H := abs_clipR_sub_le (-(limit τ)) (limit τ) (T.raw a τ n k) v
    rw [show clipR (-(limit τ)) (limit τ) v = v by
      rw [clipR,min_eq_right (abs_le.mp hv).2,max_eq_right (abs_le.mp hv).1]] at H
    exact H
  have H := abs_roundMesh_sub_le (q := 2^b) (by positivity) y
  push_cast at H
  change |roundMesh (2^b) y-v| ≤ _
  apply (abs_sub_le _ y _).trans
  linarith

end Table

lemma average_error {f g : Fin m → ℝ} [NeZero m] {z : ℝ}
    (hf : ∀ i, |f i-g i| ≤ η/2) (hg : |(𝔼 i, g i)-z| ≤ η/2) :
    |(𝔼 i, f i)-z| ≤ η := by
  have h₁ := expect_le_expect (s := (univ : Finset (Fin m))) (f := fun i => f i - g i)
    (g := fun _ => η/2) (fun i _ => (abs_le.mp (hf i)).2)
  have h₂ := expect_le_expect (s := (univ : Finset (Fin m))) (f := fun _ => -(η/2))
    (g := fun i => f i - g i) (fun i _ => (abs_le.mp (hf i)).1)
  simp [expect_sub_distrib] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hg).1,(abs_le.mp hg).2]

variable [Nonempty ι] [NeZero m]

/-- Paper: `lem:estimator`.

[Final Version, Dyadic output, p. 23](../../paper/PCP-for-PPAD-final.pdf#page=23) -/
theorem good_estimate (h : Regular g) (hs : Separated g E d) (H : Scales d a τ)
    (hx : inCube x) (hf : FarFromEndpoints g.endpoint (endpoint g E a) τ x)
    (hη : precision d a τ ε η) (hn : 0 < n) (hmesh : 96*(1/(2*(n:ℝ))) ≤ η)
    (hL : 0 < L) (hb : 1/(2*(2:ℝ)^b) ≤ ε)
    (T : Table m L) (w : Fin 7 → Word k) (addr : Fin m → ι) (i : Fin 4 × ι)
    (hR : (T.flags.reserve w).ok g E x τ)
    (hrow : ∀ j, (T.row j).correct x (T.flags.reserve w) E (j.elim i.2 addr) η)
    (hμ : |(𝔼 j, x (3,addr j)) - height x| ≤ η/2)
    (hcost : ∀ j : Index n, active (T.flags.reserve w).out (T.flags.reserve w).inc
      (T.flags.reserve w).turn j.1 →
      |(𝔼 r, cost x ((T.flags.reserve w).atGrid E a j) (addr r)) -
        score x ((T.flags.reserve w).atGrid E a j)| ≤ η/2) :
    |T.estimate a τ n b i.1 - field g E a τ x i| ≤ 2*ε := by
  let R := T.flags.reserve w
  let j := T.pick a n
  have hj : active R.out R.inc R.turn j.1 := (selected R.out R.inc R.turn (T.scores a (n := n))).1
  have hz (l : Index n) (hl : active R.out R.inc R.turn l.1) :
      |T.scores a l - score x (R.atGrid E a l)| ≤ η :=
    average_error (fun r => cost_error H hx hR hL hn (hrow (some r)) hl) (hcost l hl)
  have hm : |T.level - height x| ≤ η :=
    average_error (fun r => ((hrow (some r)).1 3).trans (by linarith [hη.1])) hμ
  have hc := (hrow none).2
  have hr : R.turn → R.out := fun h => (hR.2.2.2.2.1 h).1
  obtain ⟨h₁,h₂⟩ := local_eq (a := a) i.2 i.1 _ hc hr j hj
  have h₃ : (T.row none).bits 5 = E g.source i.2 := by rw [← hR.1]; exact hc 5 rfl
  apply Table.rounded (bounded h hs H hx (projected g E H x).1 i) _ hb
  dsimp only [Table.raw]
  rw [h₁,h₂,public_eq h₃]
  exact stability h hs H hη hx hf (draw_mem H hR hj (grid_mem hn j.2)) i
    (fun p hp h' => selection h hs H hR hx hp.1 h' hn hmesh (T.scores a) hz)
    (hz j hj) hm (((hrow none).1 i.1).trans (by linarith [hη.1]))

end
end Geo
end PcpForPpad
