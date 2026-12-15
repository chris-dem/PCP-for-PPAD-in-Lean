import PcpForPpadFormalizationAndCleanup.Outer.Codes.Tables

namespace PcpForPpad.Outer
open Matrix MatrixGroups Walk Cslib.Algorithms.Lean
noncomputable section
open scoped Classical

/-- All input-dependent exponents in the seed search are absorbed using
the macrograph tape bound. The remaining factors are fixed powers.
Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem seed_budget {r n u M : ℕ} (hm : 2^r ≤ M) (hn : n ≤ r) (hu : u ≤ r^9) :
    2^(n*96) * (Seeds.work u n + 1) ≤ M^96 * (96*M^9*M*(M+1)^2+1) := by
  have he := (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hm
  have hr := (Nat.lt_two_pow_self (n := r)).le.trans hm
  have hi := hn.trans hr
  have h := hu.trans (Nat.pow_le_pow_left hr 9)
  unfold Seeds.work
  rw [pow_mul]
  gcongr

variable (p : ℕ) [Fact p.Prime]

/-- Auxiliary. -/
def seedRun :=
  let order := ((Listing.fin 96).maps ((Listing.points p).maps (Listing.residues 2))).get
  Charged.search (Seeds.check (pointAction p)) (List.ofFn order)

/-- Auxiliary. -/
def coverRun :=
  Charged.search (coverTest (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod p)))
    (List.ofFn (Listing.factor p).get)

/-- Construct one factor's labels and its translation batch. The transitive
rotation is needed only in the proof of success.
Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
def blockRun : TimeM ℕ ((FactorLabel → Factor p) × Seeds.Batch (Point p)) :=
  ⟨(factorLabels p ((coverRun p).ret.getD 1),(seedRun p).ret.getD 0),
    (Listing.projectiveTables p).time + (coverRun p).time + (seedRun p).time⟩

/-- Auxiliary. -/
def blockBudget (m : ℕ) :=
  (m^4+m^2+1)^2 * (m+1) * 1024 * (m+1)^2 +
    m^9 * (8*(m^9+1)*(m^4+1)+1) + m^96 * (96*m^9*m*(m+1)^2+1)

/-- Paper: `lem:expansion`.

[Final Version, Uniform expansion, p. 25](../../../paper/PCP-for-PPAD-final.pdf#page=25) -/
theorem block_spec {l : ℝ} (hl : 0 ≤ l) (h : (cayley (lazySL p)).Contracts l)
    {r m : ℕ} (hr : p+1 ≤ r) (hm : 2^r ≤ m) :
    (blockRun p).time ≤ blockBudget m ∧
    (cayley (blockRun p).ret.1).Contracts l ∧ Bias (pointAction p) (blockRun p).ret.2 := by
  obtain ⟨t,ht⟩ := rotation p
  have tr : Seeds.Transitive (pointAction p t) := by
    intro i j
    obtain ⟨n,hn⟩ := ht i j
    exact ⟨n,by rw [← map_pow]; exact hn⟩
  obtain ⟨_,hs,z,hz,hb⟩ := Seeds.seed_search (pointAction p) t tr
    ((Listing.fin 96).maps ((Listing.points p).maps (Listing.residues 2))).get
  obtain ⟨hc,u,hu,cover,sq⟩ := find_cover Matrix.SpecialLinearGroup.toPGL
    (Listing.factor p).get (determinant_cover p)
  change (seedRun p).ret = some z at hz
  change (coverRun p).ret = some u at hu
  refine ⟨?_,by simpa only [factorLabels,blockRun,hu,Option.getD_some] using
    (lift_contracts _ _ _ hl h cover sq),by simpa only [Bias,blockRun,hz,Option.getD_some] using hb⟩
  have he := (Nat.lt_two_pow_self (n := r)).le.trans hm
  have hp : p ≤ m := by omega
  have hi : Fintype.card (Point p) ≤ r := by
    rw [← Nat.card_eq_fintype_card,point_count]; exact hr
  have hf : Fintype.card (Factor p) ≤ r^9 := by
    rw [← Nat.card_eq_fintype_card,factor_count]
    calc
      _ ≤ p*p^2 := Nat.mul_le_mul_left _ (Nat.sub_le ..)
      _ = p^3 := by ring
      _ ≤ r^3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hg : Fintype.card SL(2,ZMod p) ≤ p^4 := by
    have hi := Fintype.card_le_of_injective (fun a : SL(2,ZMod p) => a.val)
      (fun _ _ h => Subtype.ext h)
    apply hi.trans
    rw [← Nat.card_eq_fintype_card]
    simp [Matrix,← pow_mul]
  refine Nat.add_le_add (Nat.add_le_add (Listing.projective_budget p hp) (hc.trans ?_))
    (hs.trans (seed_budget hm hi hf))
  rw [Listing.size_eq]
  have h1 := hf.trans (Nat.pow_le_pow_left he 9)
  have h2 := hg.trans (Nat.pow_le_pow_left hp 4)
  gcongr

end
end PcpForPpad.Outer
