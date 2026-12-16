import PcpForPpadFormalizationAndCleanup.Outer.Programs.Radix

namespace PcpForPpad.Outer.Program.Op
variable {K : Type} [Field K] {n : ℕ}

/-- Auxiliary. -/
def equal : (n : ℕ) → ℕ → Op n K
  | 0, a => scale (if a = 0 then 1 else 0)
  | n+1, a => seq ((equal n (a/2)).rename Fin.succ)
    (weight 0 fun b => if b.val = a%2 then 1 else 0)

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem equal_run (n a : ℕ) (f : ArrayK n K) (x : Address n) :
    (equal n a).run f x = if val x = a then f x else 0 := by
  induction n generalizing a with
  | zero => simp [equal,run,val_sum,eq_comm,ite_mul]
  | succ n ih =>
    obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).surjective x
    change (equal (n+1) a).run f (joinBit b y) =
      if val (joinBit b y) = a then f (joinBit b y) else 0
    simp only [equal,run,join_zero,raise_run,ih,Function.comp_apply,val_join]
    split_ifs <;> first | omega | simp_all

/-- All candidates use the same operations, including endpoints at
zero and at the full size. Only the scalar coefficients read the bound.
Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
def interval : (n : ℕ) → ℕ → Op n K
  | 0, a => scale (if 0 < a then 1 else 0)
  | n+1, a => add ((interval n (a/2)).rename Fin.succ)
    (seq ((equal n (a/2)).rename Fin.succ) (weight 0 fun b => if b.val < a%2 then 1 else 0))

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem interval_run (n a : ℕ) (f : ArrayK n K) (x : Address n) :
    (interval n a).run f x = if val x < a then f x else 0 := by
  induction n generalizing a with
  | zero => simp [interval,run,val_sum,ite_mul]
  | succ n ih =>
    obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).surjective x
    change (interval (n+1) a).run f (joinBit b y) =
      if val (joinBit b y) < a then f (joinBit b y) else 0
    simp only [interval,run,Pi.add_apply,join_zero,raise_run,ih,equal_run,Function.comp_apply,val_join]
    split_ifs <;> first | omega | simp_all

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem mask_sizes (n a : ℕ) :
    (equal (K := K) n a).size = n+1 ∧ (interval (K := K) n a).size ≤ (n+2)^2 := by
  induction n generalizing a with
  | zero => simp [equal,interval,size]
  | succ n ih =>
    obtain ⟨he,hb⟩ := ih (a/2)
    simp only [equal,interval,size,size_rename,he]
    exact ⟨trivial,by nlinarith⟩

end PcpForPpad.Outer.Program.Op
