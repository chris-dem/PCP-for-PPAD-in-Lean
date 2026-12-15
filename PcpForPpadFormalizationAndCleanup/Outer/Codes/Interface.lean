import PcpForPpadFormalizationAndCleanup.Outer.Codes.Budgets
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Restricted
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Lines

namespace PcpForPpad.Outer
open Walk
noncomputable section

/-- Auxiliary. -/
def editFactor (d : ℕ) : ℝ := 4*(1+4*d)

/-- Auxiliary. -/
def threshold (d : ℕ) (C δ l : ℝ) :=
  min (1/(64*C*d)) ((δ-l)/4/(1+editFactor d)) / 2

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem threshold_pos {d : ℕ} (hd : 0 < d) {C δ l : ℝ} (hc : 0 < C) (hl : l < δ) :
    0 < threshold d C δ l := by
  have := sub_pos.mpr hl
  unfold threshold editFactor
  positivity

variable {V D G U K : Type} [Group G] [Field K] [Fintype G] [Fintype V] [Fintype D]
  [DecidableEq V] [DecidableEq D] [Nonempty V] [Nonempty D]
  (P : Walk V D) (u l : ℝ)

/-- The input and output types of the packed map, a test of the actual
code, and the correcting axis are linked by the same data.
Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
def Guarantees (a : V × D → G) (T : Bool → V × D → (U → K) ≃ₗ[K] (U → K))
    (ht : ∀ i j, Function.Commute (T true i) (T false j))
    {c : ℕ} (par : Tag c ↪ D) (x : Variables c D → K) :=
  let L := localChecks P x
  let S := cayleySquare a T L ht
  let M := encoder a T P par x
  let d := Fintype.card (V × D)
  let C := agreementConstant (Fintype.card D) (delta u)
  ∃ h : M.OuterCodeLaws,
    let encode := packedEncode a T P par x h
    Function.Injective encode ∧
    (∀ y, S.jointReject (information par) (encode y) = ∅) ∧
    (∀ z, let θ := density (S.jointReject (information par) z)
          θ ≤ threshold d C (delta u) l → ∃ y, Square.dist z (encode y) ≤ editFactor d * θ) ∧
    (∀ b, Separated (L true b).valid (delta u)) ∧ (leftCayley a).Contracts l ∧
    (∀ y, (checkedAxis (leftCayley a) (rowTwist (T true)) (L true)).Exact (rowsOf (encode y)))

variable {P u l} {c : ℕ}

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem guarantees (hp : P.Contracts u) (hu : 0 ≤ u) (hb : u < 1/10000)
    (hl : 0 ≤ l) (hl' : l ≤ 1/(8 * agreementConstant (Fintype.card D) (delta u)))
    (hgap : l ≤ delta u/16)
    (a : V × D → G) (ha : (cayley a).Contracts l)
    (T : Bool → V × D → (U → K) ≃ₗ[K] (U → K))
    (ht : ∀ i j, Function.Commute (T true i) (T false j))
    (par : Tag c ↪ D) [Nonempty (Info (V := V) par)] (hc : c = Fintype.card D/16)
    (x : Variables c D → K) (hm : ∀ b, FullMinors (scalarMatrix x b))
    (laws : (encoder a T P par x).OuterCodeLaws) :
    Guarantees P u l a T ht par x := by
  refine ⟨laws,packed_injective _ _ _ _ _ _,complete_test _ _ _ _ _ _ _,
    ?_,checks_distance hp hu hc hm true,left_contracts ha,fun y =>
    exact_rows _ _ _ _ _ (packed_valid a T ht P par x laws y)⟩
  intro z θ hθ
  let C := agreementConstant (Fintype.card D) (delta u)
  let d := Fintype.card (V × D)
  have hd : 0 < d := Fintype.card_pos
  have hδ : 0 < delta u := by unfold delta; linarith
  have hC : 0 < C := by unfold C agreementConstant; positivity
  have hpos := threshold_pos hd hC (by linarith : l < delta u)
  have h : θ < min (1/(64*C*d)) ((delta u-l)/4/(1+editFactor d)) := by
    change θ ≤ threshold d C (delta u) l at hθ
    unfold threshold at hθ hpos
    linarith
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  have h3 := (lt_div_iff₀ (by unfold editFactor; positivity : 0 < 1+editFactor d)).mp h2
  rw [mul_comm] at h3
  exact code_proximity a T ht P par x laws hp hu hb hc hm ha hl hl' z h1 h3

/-- Apply the packed guarantees directly to the result of the deterministic
constructor, without choosing the generators or the checks again.
Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem Public.Valid.codes {r : ℕ} {L : IndexGroup r} [DecidableEq L.Bit] [DecidableEq L.H]
    {f : Fin 3 → Bits L.Bit} {out : Public V D (Gamma L.perm) K}
    {p : OuterParams} (h : Public.Valid L P p.spectral f out)
    (hp : P.Contracts p.l₀) (hd : Fintype.card D = p.d₀)
    (hc : p.agreement = agreementConstant p.d₀ (delta p.l₀))
    {W : Type} [Fintype W] (w : W → Slot) :
    Guarantees P p.l₀ p.spectral out.labels (bundleMap L.perm K f out.labels w)
      (bundle_commute L.perm K f out.labels w) out.par out.checks := by
  obtain ⟨ha,hi,hm,hs⟩ := h
  obtain ⟨hl,hu⟩ := le_min_iff.mp p.target.2
  rw [hc,← hd] at hl
  exact guarantees hp p.base.1 p.base.2 p.target.1.le hl hu out.labels ha _ _ out.par rfl
    out.checks hm (bundle_laws L.perm K f out.labels w P out.par out.checks hs)

/-- After preparing the family, specialize the common checks once and
reuse them for every finite list of slots.
Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem Prepared.codes {r : ℕ} {L : IndexGroup r} [DecidableEq L.Bit] [DecidableEq L.H]
    (h : Prepared L P l K) (hp : P.Contracts u) (hu : 0 ≤ u) (hb : u < 1/10000)
    (hl : 0 ≤ l) (hl' : l ≤ 1/(8*agreementConstant (Fintype.card D) (delta u)))
    (hgap : l ≤ delta u/16) :
    ∃ (a : V × D → Gamma L.perm) (par : Tag (Fintype.card D/16) ↪ D),
      ∀ e : Fin 3 → Bits L.Bit, ∃ x : Variables (Fintype.card D/16) D → K,
        ∀ {W : Type} [Fintype W] (w : W → Slot),
          Guarantees P u l a (bundleMap L.perm K e a w) (bundle_commute L.perm K e a w) par x := by
  obtain ⟨a,par,ha,hi,choose⟩ := h
  refine ⟨a,par,fun e => ?_⟩
  obtain ⟨x,hm,hs⟩ := choose e
  exact ⟨x,fun {W} _ w => guarantees hp hu hb hl hl' hgap a ha _ _ par rfl x hm
    (bundle_laws L.perm K e a w P par x hs)⟩

end
end PcpForPpad.Outer
