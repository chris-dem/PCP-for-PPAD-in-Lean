import PcpForPpadFormalizationAndCleanup.Outer.Representation.Degree

namespace PcpForPpad.Outer.Evolution

/-- All descendants are retained, including the differences of verification data.
Paper: `lem:tuple-closure`.

[Final Version, Tuple differences, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
inductive Tower (S X : Type) : ℕ → Type where
  | leaf (value : X) : Tower S X 0
  | branch {d : ℕ} (value : X) (child : S → Tower S X d) : Tower S X (d+1)

namespace Tower
variable {S B X : Type} [AddCommGroup B] [AddCommGroup X] (h : S → B)

/-- Auxiliary. -/
def read : {d : ℕ} → Tower S X d → X
  | _, leaf x => x
  | _, branch x _ => x

/-- Paper: `lem:tuple-closure`.

[Final Version, Tuple differences, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
def prepare : (d : ℕ) → (B → X) → B → Tower S X d
  | 0, f, b => leaf (f b)
  | d+1, f, b => branch (f b) (fun s => prepare d (diff (h s) f) b)

/-- Auxiliary. -/
lemma read_prepare (d : ℕ) (f : B → X) (b : B) : read (prepare h d f b) = f b := by
  cases d <;> rfl

/-- Every addition uses the old child value. No updated child is read.
Paper: `lem:tuple-closure`.

[Final Version, Tuple differences, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
def update (s : S) : {d : ℕ} → Tower S X d → Tower S X d
  | _, leaf x => leaf x
  | _, branch x u => branch (x + read (u s)) (fun j => update s (u j))

variable {d : ℕ} {f : B → X}

/-- Paper: `lem:tuple-closure`.

[Final Version, Tuple differences, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem update_prepare (hf : Degree d f) (s : S) (b : B) :
    update s (prepare h d f b) = prepare h d f (b+h s) := by
  induction d generalizing f with
  | zero =>
    have he : f (b+h s) = f b := sub_eq_zero.mp (congrFun (hf (h s)) b)
    simp [prepare,update,he]
  | succ d ih =>
    simp only [prepare,update,read_prepare,ih (hf _)]
    simp [diff]

/-- Paper: `lem:tuple-closure`.

[Final Version, Tuple differences, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem reverse_prepare (hf : Degree d f) (s t : S) (ht : h t = -h s) (b : B) :
    update t (update s (prepare h d f b)) = prepare h d f b := by
  rw [update_prepare h hf,update_prepare h hf,ht,add_neg_cancel_right]

/-- Auxiliary. -/
def slots (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => 1 + q * slots q m

/-- Paper: `lem:tuple-closure`.

[Final Version, Tuple differences, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem slot_bound (q m : ℕ) : slots q m ≤ (q+1)^m := by
  induction m with
  | zero => simp [slots]
  | succ m ih =>
    rw [slots,pow_succ]
    have hb : 1 ≤ (q+1)^m := Nat.one_le_pow m _ (by omega)
    nlinarith [Nat.mul_le_mul_left q ih]

end Tower
end PcpForPpad.Outer.Evolution
