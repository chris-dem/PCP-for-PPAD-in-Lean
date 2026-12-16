import PcpForPpadFormalizationAndCleanup.Outer.Representation.Bounds
import PcpForPpadFormalizationAndCleanup.Outer.Representation.Systematic

namespace PcpForPpad.Outer.Evolution
open Polynomial Walk
noncomputable section

/-- Auxiliary. -/
def entry (A B r : ℕ) := Tables.charge r (r^9) + 65536*((A+r*B)*4+2)^2

/-- Here D counts oriented labels and J bounds the number of clock bits per address bit.
Paper: `lem:outer-size`.

[Final Version, Width and costs, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
def recoveryPoly (D rows A B M J base L : ℕ) : Polynomial ℕ :=
  let r := C M * X
  let h := r^9
  let g := r*h
  let u := D*2
  let c := C J*r+1
  let b := 16*(r+1)*(h*h+h+h*r+r+1)*(r+h+2) + 65536*((C A+r*C B)*4+2)^2
  let solve := 8*b*C (rows+D+1)*C (D^2) + 4*b*C (rows+D)*C (D+1)
  let dec := C (2^D)*(C u*solve+C ((u+1)*(D+1)*(rows+1))*(b+1)*8+1)
  let one := 4*dec + C (16*(D+1))*(C u+c+1)^2*(b+1)
  (g+2)*(g*one) + (g+96*X+c+1)*((X+1+C base)^L+b+1)^2

set_option maxHeartbeats 600000 in
/-- Paper: `lem:outer-size`.

[Final Version, Width and costs, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem charges {N k c g r w : ℕ} (D rows A B M J base L : ℕ)
    (hg : g ≤ M*N*(M*N)^9) (hr : r ≤ M*N) (hk : k ≤ 96*N)
    (hc : c ≤ J*(M*N)+1) (hw : w ≤ width N base L) :
    (g+2)*(g*localCharge D (entry A B r) rows (D*2) c) +
      (g+k+c+1)*(w+entry A B r+1)^2 ≤ (recoveryPoly D rows A B M J base L).eval N := by
  have he : entry A B r ≤ entry A B (M*N) := by
    unfold entry Tables.charge Tables.width Tables.cells
    gcongr
  have hn := bitBound_linear N
  unfold width at hw
  have hu : w ≤ (N+1+base)^L := hw.trans (by gcongr)
  simp only [recoveryPoly,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_one,eval_ofNat]
  change _ ≤ (M*N*(M*N)^9+2)*(M*N*(M*N)^9*
      localCharge D (entry A B (M*N)) rows (D*2) (J*(M*N)+1)) +
    (M*N*(M*N)^9+96*N+(J*(M*N)+1)+1)*((N+1+base)^L+entry A B (M*N)+1)^2
  unfold localCharge decodeCharge solveCharge
  gcongr

/-- Paper: `lem:outer-size`.

[Final Version, Width and costs, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem check_count {V D K : Type} [Fintype V] [DecidableEq V] [Field K]
    (P : Walk V D) {a : ℕ} (x : Variables a D → K) (b : Bool) :
    (localChecks P x true b).checks.length = Fintype.card V * (a+a) := by
  simp [localChecks,LocalCode.edgeCode,star,List.length_flatMap,Function.comp_def]

/-- Auxiliary. -/
def baseSize (D A B M J : ℕ) := (4*D^2*2*((A+B)*4)+J+3)*(M+3)

/-- Paper: `lem:outer-size`.

[Final Version, Width and costs, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem pad_square {N m r : ℕ} (D A B M J L : ℕ) (hL : 1 < L)
    (hN : 2 ≤ N) (hr : 2^r ≤ M*N) (hp : 1 ≤ r)
    (hm : bitBound m ≤ 4*D^2*2*((A+r*B)*4)+(J*r+1)+2) :
    ∃ pad : ℕ, bitBound m+pad = width N (baseSize D A B M J) L := by
  refine padding (A := 4*D^2*2*((A+B)*4)+J+3) (logarithmic hN hr) ?_ ?_ hL
  · rw [pow_one]
    have ha : A+r*B ≤ (A+B)*r := by rw [add_mul,mul_comm B]; gcongr; nlinarith
    exact hm.trans ((Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 4 ha)) _) _).trans
      (by nlinarith))
  · simp [baseSize]

end
end PcpForPpad.Outer.Evolution
