import PcpForPpadFormalizationAndCleanup.Outer.Programs.Alignment
import PcpForPpadFormalizationAndCleanup.Outer.Programs.Scalar

namespace PcpForPpad.Outer.Program
open Walk
noncomputable section

/-- The only spatial instructions are right pulls from the fixed list.
A modulation is realized by the three shared-line comparisons.
Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
inductive Code (K : Type) where
  | keep
  | scale (a : K)
  | pull (b i : Fin 3)
  | sign (b : Fin 3)
  | add (p q : Code K)
  | seq (p q : Code K)

variable {r n : ℕ} (L : IndexGroup r) [DecidableEq L.Bit] {K : Type} [Field K]

/-- Auxiliary. -/
def firstBits (b : Fin 3) : Bits L.Bit := Pi.single (starts L b) 1

/-- Auxiliary. -/
def movesAt (b i : Fin 3) : Gamma L.perm :=
  ![translateBy L.perm (firstBits L b),pureH L.perm (rotations L b),
    pureH L.perm (rotations L b)⁻¹] i

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem pull_port {D B : Type} (a : D → Gamma L.perm) (h : B → L.H) (b i : Fin 3) :
    queries L.perm a h (firstBits L) (rotations L) (.some (.inr (.inr (b,i)))) =
      Equiv.mulRight (movesAt L b i) := rfl

namespace Code
local notation "G" => Gamma L.perm

/-- Auxiliary. -/
def eval : Code K → (G → K) → G → K
  | keep, x => x
  | scale a, x => a • x
  | pull b i, x => fun k => x (k * movesAt L b i)
  | sign b, x => fun k => walsh K (firstBits L b) (coords L.perm k).1 * x k
  | add p q, x => p.eval x + q.eval x
  | seq p q, x => q.eval (p.eval x)

/-- Auxiliary. -/
def size : Code K → ℕ
  | keep => 0
  | scale _ | pull _ _ => 1
  | sign _ => 3
  | add p q => p.size + q.size + 1
  | seq p q => p.size + q.size

/-- Auxiliary. -/
def repeatPull (b i : Fin 3) : ℕ → Code K
  | 0 => keep
  | t+1 => seq (repeatPull b i t) (pull b i)

omit [Field K] in
lemma repeat_size (b i : Fin 3) (t : ℕ) : (repeatPull (K := K) b i t).size = t := by
  induction t <;> simp_all [repeatPull,size]

lemma repeat_eval (b i : Fin 3) (t : ℕ) (x : G → K) (k : G) :
    eval L (repeatPull b i t) x k = x (k * (movesAt L b i)^t) := by
  induction t generalizing k with
  | zero => simp [eval,repeatPull]
  | succ t ih => simp only [repeatPull,eval,ih,pow_succ',mul_assoc]

/-- Auxiliary. -/
def align (b : Fin 3) (t : ℕ) (p : Code K) :=
  seq (repeatPull b 2 t) (seq p (repeatPull b 1 t))

omit [DecidableEq L.Bit] in
lemma pure_pow (u : L.H) (t : ℕ) : (pureH L.perm u)^t = pureH L.perm (u^t) := by
  exact (map_pow (SemidirectProduct.inr (φ := onBits L.perm)) u t).symm

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem align_flip (b : Fin 3) (t : ℕ) (x : G → K) (k : G) :
    eval L (align b t (pull b 0)) x k =
    x (k * translateBy L.perm (shift L.perm ((rotations L b)^t) (firstBits L b))) := by
  simp only [align,eval,repeat_eval]
  change x (k * (pureH L.perm (rotations L b))^t * translateBy L.perm (firstBits L b) *
    (pureH L.perm (rotations L b)⁻¹)^t) = _
  rw [pure_pow,pure_pow,inv_pow,← conjugate,mul_assoc k,mul_assoc k,mul_assoc]

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem align_sign (b : Fin 3) (t : ℕ) (x : G → K) (k : G) :
    eval L (align b t (sign b)) x k =
    walsh K (shift L.perm ((rotations L b)^t) (firstBits L b)) (coords L.perm k).1 * x k := by
  simp only [align,eval,repeat_eval]
  change walsh K _ (coords L.perm (k * (pureH L.perm (rotations L b))^t)).1 *
    x (k * (pureH L.perm (rotations L b))^t * (pureH L.perm (rotations L b)⁻¹)^t) = _
  rw [pure_pow,pure_pow,inv_pow,rotate_sign]
  have hi (a : L.H) : pureH L.perm a⁻¹ = (pureH L.perm a)⁻¹ := by
    exact map_inv (SemidirectProduct.inr (φ := onBits L.perm)) a
  rw [hi,mul_inv_cancel_right]

end Code
end
end PcpForPpad.Outer.Program
