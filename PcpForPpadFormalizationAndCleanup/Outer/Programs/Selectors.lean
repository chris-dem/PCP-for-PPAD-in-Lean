import PcpForPpadFormalizationAndCleanup.Outer.Programs.Filter
import PcpForPpadFormalizationAndCleanup.Outer.Programs.Lower

namespace PcpForPpad.Outer.Program
open Finset
noncomputable section

variable {H I X : Type} [Group H] [Fintype I] [DecidableEq I]
  (ρ : H →* Equiv.Perm I) (K : Type) [Field K]
  [AddCommGroup X] [Module K X]
local notation "G" => Gamma ρ
local notation "EndK" => Module.End K (G → X)

omit [Fintype I] in
/-- Auxiliary. -/
def select (i : I) (p : ZMod 2 → Prop) [DecidablePred p] : EndK where
  toFun f k := (2:K)⁻¹ • (((if p 0 then (1:K) else 0) + (if p 1 then 1 else 0)) • f k +
    ((if p 0 then (1:K) else 0) - (if p 1 then 1 else 0)) •
      f (k * translateBy ρ (Pi.single i 1)))
  map_add' f g := by funext k; simp [smul_add]; abel
  map_smul' t f := by funext k; simp [smul_add,smul_comm t]

variable (ν : Bits I) (f : Gamma ρ → X)

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem mode_select (h : (2:K) ≠ 0) (i : I) (p : ZMod 2 → Prop) [DecidablePred p] :
    select ρ K i p (mode ρ K ν f) = if p (ν i) then mode ρ K ν f else 0 := by
  have he (k : G) : mode ρ K ν f (k * translateBy ρ (Pi.single i 1)) =
      ((-1:K)^(ν i).val) • mode ρ K ν f k := by
    have hu : walsh K ν (Pi.single i 1) = (-1)^(ν i).val := by
      simp [walsh,dotBit,Pi.single_apply]
    rw [mode,right_move]
    simp [translateBy,walsh_add,hu,mode,← mul_smul,mul_comm]
  funext k
  simp only [select,LinearMap.coe_mk,AddHom.coe_mk,he]
  have hv : ν i = 0 ∨ ν i = 1 := (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) _
  simp only [← mul_smul,← add_smul]
  have hs : ∀ a b : K, a+b + (a-b) * (-1)^((ν i).val) =
      2 * (if ν i = 0 then a else b) := by
    intro a b
    rcases hv with hi|hi <;> rw [hi] <;> simp [ZMod.val_one_eq_one_mod] <;> ring
  rw [hs,← mul_assoc,inv_mul_cancel₀ h,one_mul]
  rcases hv with hi|hi <;> simp [hi,ite_smul,ite_apply]

/-- Auxiliary. -/
def pinpoint : {n : ℕ} → (Fin n → I) → ℕ → EndK
  | 0, _, t => (if t = 0 then (1:K) else 0) • LinearMap.id
  | n+1, e, t => (select ρ K (e 0) (fun b => b.val = t%2)).comp
      (pinpoint (n := n) (e ∘ Fin.succ) (t/2))

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
def below : {n : ℕ} → (Fin n → I) → ℕ → EndK
  | 0, _, t => (if 0 < t then (1:K) else 0) • LinearMap.id
  | n+1, e, t => below (n := n) (e ∘ Fin.succ) (t/2) +
      (select ρ K (e 0) (fun b => b.val < t%2)).comp
        (pinpoint ρ K (n := n) (e ∘ Fin.succ) (t/2))

/-- Auxiliary. -/
def asFin (z : ZMod 2) : Fin 2 := ⟨z.val,z.val_lt⟩

/-- Auxiliary. -/
def rankAt {n : ℕ} (e : Fin n → I) (v : Bits I) : ℕ := val fun j => asFin (v (e j))

omit [Fintype I] [DecidableEq I] in
lemma rank_succ {n : ℕ} (e : Fin (n+1) → I) :
    rankAt e ν = (ν (e 0)).val + 2 * rankAt (e ∘ Fin.succ) ν := by
  have hj : (fun j => asFin (ν (e j))) = joinBit (asFin (ν (e 0))) (fun j => asFin (ν (e j.succ))) := by
    funext j
    cases j using Fin.cases <;> simp
  unfold rankAt
  rw [hj,val_join]
  rfl

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem selectors (h : (2:K) ≠ 0) {n : ℕ} (e : Fin n → I) (t : ℕ) :
    pinpoint ρ K e t (mode ρ K ν f) = (if rankAt e ν = t then mode ρ K ν f else 0) ∧
    below ρ K e t (mode ρ K ν f) = (if rankAt e ν < t then mode ρ K ν f else 0) := by
  induction n generalizing t with
  | zero => simp [pinpoint,below,rankAt,val_sum,eq_comm,ite_smul]; split_ifs <;> simp
  | succ n ih =>
    obtain ⟨he,hb⟩ := ih (e ∘ Fin.succ) (t/2)
    have hv : (ν (e 0)).val < 2 := (ν (e 0)).val_lt
    simp only [pinpoint,below,LinearMap.comp_apply,LinearMap.add_apply,he,hb,
      apply_ite (select ρ K _ _),map_zero,mode_select ρ K ν f h,rank_succ]
    split_ifs <;> first | omega | simp_all

variable {n : ℕ} (e : Fin n ≃ I)

/-- Auxiliary. -/
def number : Bits I ≃ Fin (2^n) where
  toFun v := digit fun i => asFin (v (e i))
  invFun j := fun i => asZ (digit.symm j (e.symm i))
  left_inv v := by
    funext i
    simp [asZ,asFin]
    rfl
  right_inv j := by
    apply digit.symm.injective
    simp
    rfl

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem single_mode (h : (2:K) ≠ 0) :
    pinpoint ρ K e (rankAt e ν) f = mode ρ K ν f := by
  have hr (w : Bits I) : rankAt e w = rankAt e ν ↔ w = ν :=
    ⟨fun he => (number e).injective (Fin.ext he), by rintro rfl; rfl⟩
  conv_lhs => arg 2; rw [← mode_sum ρ K f h]
  rw [map_sum]
  simp_rw [fun v => (selectors ρ K v f h e (rankAt e ν)).1,hr]
  simp

/-- Auxiliary. -/
def initial (t : ℕ) := univ.filter (fun v => rankAt e v < t)

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem initial_succ (j : Fin (2^n)) :
    initial e (j.val+1) = insert ((number e).symm j) (initial e j.val) ∧
    (number e).symm j ∉ initial e j.val := by
  have hr (w : Bits I) : rankAt e w = ((number e) w).val := rfl
  constructor
  · ext v
    simp only [initial,mem_filter,mem_univ,true_and,mem_insert,hr,
      Equiv.eq_symm_apply,Fin.ext_iff]
    omega
  · simp [initial,hr]

variable [Fintype H]

/-- The subprogram for each group element differs only in the ordering of its bits.
Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem averaged (h : (2:K) ≠ 0) (t : ℕ) :
    (Fintype.card H : K)⁻¹ • ∑ a : H, below ρ K (ρ a ∘ e) t f =
      cutoff ρ K f (initial e t) := by
  unfold cutoff block
  rw [← smul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  conv_lhs => arg 2; rw [← mode_sum ρ K f h]
  rw [map_sum,initial,sum_filter]
  apply Fintype.sum_equiv (shift ρ a).symm.toEquiv
  intro v
  rw [(selectors ρ K v f h _ t).2]
  have hr : rankAt (ρ a ∘ e) v = rankAt e ((shift ρ a).symm v) := rfl
  simp [hr]

omit [Fintype H] in
/-- A single right pull of a selected frequency reads its coefficient at any H-index.
Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem focus (k : Gamma ρ) (u : H) :
    let l := k * pureH ρ (k.right⁻¹*u)
    walsh K ν (coords ρ l).1 • mode ρ K ν f l = coeff ρ K ν f u := by
  intro l
  rw [mode,← mul_smul,← walsh_add,twice]
  have he : l.right = u := by simp [l,pureH]
  simp [he,walsh,dotBit]

end
end PcpForPpad.Outer.Program
