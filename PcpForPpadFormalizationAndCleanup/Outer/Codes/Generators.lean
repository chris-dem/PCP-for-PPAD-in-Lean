import PcpForPpadFormalizationAndCleanup.Outer.Codes.BlockRun

namespace PcpForPpad.Outer
open Walk Cslib.Algorithms.Lean
noncomputable section

/-- Auxiliary. -/
abbrev pairedFintype (Y : Type) [Fintype Y] (n : ℕ) : Fintype (Paired Y n) := inferInstance

variable {r : ℕ} (L : IndexGroup r)

/-- Auxiliary. -/
def smallLabels : HLabel → L.H :=
  productLabels (blockRun L.a).ret.1
    (productLabels (blockRun L.b).ret.1 (blockRun L.c).ret.1)

/-- Auxiliary. -/
def seedLabels (i : SeedLabel) : Bits L.Bit :=
  Sum.elim ((blockRun L.a).ret.2 i.1)
    (Sum.elim ((blockRun L.b).ret.2 i.2.1) ((blockRun L.c).ret.2 i.2.2))

/-- Auxiliary. -/
def wordCost (k n m R : ℕ) :=
  let h := R^9
  let _ := pairedFintype (OuterLabel k) n
  let d := Fintype.card (Paired HLabel m) + Fintype.card (Paired (OuterLabel k) n)
  (Tables.cells R h + 1) * (h+1) * 4096 * (R+1)^3 +
    d * 16 * (m+n+1) * (k+1) * Tables.charge R h

/-- Auxiliary. -/
def walkBudget (k n m M : ℕ) := 3 * blockBudget M + wordCost k n m M

/-- Build both lists from the same three blocks. Charge dense product,
inverse and action tables, then at most two words and a final inversion
and multiplication for each output label.
Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
def generators (k n m : ℕ) :
    TimeM ℕ ((Paired HLabel m → L.H) × (Paired (OuterLabel k) n → Gamma L.perm)) :=
  let h := smallLabels L
  let g := combined L.perm (words h k) (seedLabels L)
  ⟨(pairWords h m,pairWords g n),
    (blockRun L.a).time + (blockRun L.b).time + (blockRun L.c).time + wordCost k n m r⟩

/-- Auxiliary. -/
def SymmetricList {Y D : Type} [Group Y] [Fintype Y] [Fintype D]
    {n : ℕ} (a : Paired D n → Y) (l : ℝ) :=
  (∀ i, a i.swap = (a i)⁻¹) ∧ (cayley a).Contracts l

set_option maxHeartbeats 600000 in
/-- Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem expansion (hbg : BGElementaryGap) {l : ℝ} (hl : 0 < l) :
    ∃ k n m : ℕ, ∀ {r M : ℕ} (L : IndexGroup r) [DecidableEq L.Bit], 2^r ≤ M →
      let run := generators L k n m
      run.time ≤ walkBudget k n m M ∧
        SymmetricList run.ret.1 l ∧ SymmetricList run.ret.2 l := by
  obtain ⟨u,hu,hlt,h⟩ := elementary_expansion hbg
  let s := (1+(1+u)/2)/2
  have hs : 0 ≤ s := by unfold s; positivity
  have ht : s < 1 := by unfold s; linarith
  obtain ⟨k,_,hk⟩ := power_length hs ht (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨n,_,hn⟩ := power_length (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) hl
  obtain ⟨m,_,hm⟩ := power_length hs ht hl
  refine ⟨k,n,m,fun {r M} G _ hM => ?_⟩
  have hr := G.size
  obtain ⟨ta,ha,ba⟩ := block_spec G.a hu (h _) (by omega : G.a+1 ≤ r) hM
  obtain ⟨tb,hb,bb⟩ := block_spec G.b hu (h _) (by omega : G.b+1 ≤ r) hM
  obtain ⟨tc,hc,bc⟩ := block_spec G.c hu (h _) (by omega : G.c+1 ≤ r) hM
  have small : (cayley (smallLabels G)).Contracts s := by
    unfold smallLabels
    rw [product_eq,product_eq]
    have hbc := product_contracts _ _ hb hc hu hu
    rw [max_self] at hbc
    exact (product_contracts _ _ ha hbc hu (by positivity)).mono
      (by rw [max_eq_right (by linarith : u ≤ (1+u)/2)])
  have bias : Bias G.perm (seedLabels G) := by
    have eq : G.perm = join (pointAction G.a) (join (pointAction G.b) (pointAction G.c)) := by
      ext x (i|i|i) <;> rfl
    rw [eq]
    have hjoin := join_bias ba (join_bias bb bc)
    exact hjoin
  have hw : (cayley (words (smallLabels G) k)).Contracts (s^k) := by
    rw [words_eq]; exact small.power hs k
  have big := (combined_gap _ _ _ hw (by positivity) bias).mono
    (by linarith : 1/2 + 2*s^k ≤ 3/4)
  obtain ⟨sm,sm'⟩ := symmetric_power _ hs small m
  let _ := pairedFintype (OuterLabel k) n
  obtain ⟨sg,sg'⟩ := symmetric_power (D := OuterLabel k) _ (by norm_num) big n
  refine ⟨?_,⟨sm,sm'.mono hm.le⟩,⟨sg,sg'.mono hn.le⟩⟩
  have hrM := (Nat.lt_two_pow_self (n := r)).le.trans hM
  refine Nat.add_le_add (show (blockRun G.a).time + (blockRun G.b).time +
    (blockRun G.c).time ≤ 3 * blockBudget M by omega) (show wordCost k n m r ≤ wordCost k n m M from ?_)
  unfold wordCost Tables.charge Tables.width Tables.cells
  dsimp only
  gcongr

end
end PcpForPpad.Outer
