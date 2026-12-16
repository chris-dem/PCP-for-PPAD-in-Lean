import PcpForPpadFormalizationAndCleanup.Outer.Representation.Install
import PcpForPpadFormalizationAndCleanup.Outer.Representation.Charges
import PcpForPpadFormalizationAndCleanup.Outer.Representation.Correct

namespace PcpForPpad.Outer.Evolution
open Walk
noncomputable section

variable {n : ℕ} (I : EOLCircuitInstance n)

/-- Paper: `lem:outer-install`.

[Final Version, Decoder contracts, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
def Core.Corrects (x : Core I) (q : ℕ) (radius : ℝ) :=
  ∃ (G Q : Type) (_ : Fintype G) (_ : Fintype Q) (sites : G ≃ Fin (x.lastSite+1))
      (P : Walk G Q) (rule : (Bool × Q → Word x.bits) → Word x.bits),
    Fintype.card Q = q ∧ ∀ S : Set G, density S ≤ radius → ∀ t : ℕ,
      ∃ T : Set G, density T ≤ density S/2^t ∧
        ∀ v w, agrees S w (x.encode v ∘ sites) →
          agrees T ((step P rule)^[t] w) (x.encode v ∘ sites)

/-- Paper: `lem:outer-install`.

[Final Version, Decoder contracts, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
def Delivered (x : Core I) (q base L C : ℕ) (δ : ℝ) (cost : Polynomial ℕ) :=
  x.bits = width I.N base L ∧
  (x.lastSite+1)*x.bits ≤ C*I.N*bitBound I.N^(9+L) ∧
  x.Certified I (δ/4) cost ∧ x.Corrects I q (δ/8)

variable {V D G U K : Type} [Group G] [Field K] [DecidableEq G] [DecidableEq U]
  [DecidableEq K] [Fintype K] [Fintype U] [Fintype G] [Nonempty V] [Nonempty D]
  [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
  {a r M A B : ℕ} {u l : ℝ}
  (g : V × D → G) (T : Bool → V × D → (U → K) ≃ₗ[K] (U → K))
  (P : Walk V D) (par : Tag a ↪ D) (x : Variables a D → K)
  (ht : ∀ i j, Function.Commute (T true i) (T false j))

/-- Auxiliary. -/
def alphabet (d : Listing D) (w : Listing U) (f : Listing K) (c : ℕ) :=
  ((Listing.fin 4).maps (d.maps ((d.pair w).maps f))).pair ((Listing.fin c).maps Listing.bool)

omit [DecidableEq K] [DecidableEq U] [Field K] [Nonempty D] in
lemma alphabet_bound (d : Listing D) (w : Listing U) (f : Listing K) (c b : ℕ)
    (hk : Fintype.card K ≤ 2^b) :
    bitBound (alphabet d w f c).size ≤ 4*(Fintype.card D)^2*Fintype.card U*b+c+2 := by
  classical
  apply Nat.clog_le_of_le_pow
  have he : (alphabet d w f c).size ≤ 2^(4*(Fintype.card D)^2*Fintype.card U*b+c) := by
    rw [Listing.size_eq]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    refine le_trans (b := (((2^b)^(Fintype.card D * Fintype.card U))^Fintype.card D)^4 *
      2^c) (by gcongr) ?_
    simp only [← pow_mul,← pow_add]
    exact le_of_eq (by congr 1; ring)
  rw [pow_add]
  have : 0 < 2^(4*(Fintype.card D)^2*Fintype.card U*b+c) := by positivity
  omega

set_option maxHeartbeats 800000 in
/-- Paper: `lem:outer-install`.

[Final Version, Decoder contracts, p. 35](../../../paper/PCP-for-PPAD-final.pdf#page=35) -/
theorem square_core (h : Guarantees P u l g T ht par x)
    (hl : 0 ≤ l) (hb : l ≤ delta u/16) (hp : 0 < delta u) (hu : delta u ≤ 1)
    (i : Info (V := V) par) (sites : Listing G) (labels : Listing (V × D))
    (slots : Listing U) (letters : Listing K) (hs : Fintype.card U = 2)
    (hfit : Macro.bits I ≤ Fintype.card G*2)
    (hr : 2^r ≤ M*I.N) (hr' : 1 ≤ r) (hg : Fintype.card G ≤ 2^r*r^9)
    (hk : Fintype.card K ≤ 2^((A+r*B)*4)) (J L : ℕ) (hL : 1 < L) :
    let q := Fintype.card (V × D)
    let base := baseSize q A B M J
    let cost := recoveryPoly q (Fintype.card V*(a+a)) A B M J base L
    ∃ z : Core I, z.d = J*r ∧ z.lastSite+1 = Fintype.card G ∧
      Delivered I z q base L (M*(M+3)^9*(1+base)^L) (delta u) cost := by
  intro q base cost
  let c := J*r+1
  let book := alphabet labels slots letters c
  have hsize : 0 < sites.size := by rw [Listing.size_eq]; exact Fintype.card_pos
  let s := sites.size-1
  have he : s+1 = sites.size := Nat.sub_add_cancel hsize
  let order := sites.get.symm.trans (finCongr he.symm)
  let loc := (Listing.fin (Macro.bits I)).first (sites.pair slots) (by
    simp only [Listing.size_eq,Fintype.card_fin,Fintype.card_prod,hs]
    exact hfit)
  obtain ⟨laws,hR⟩ := square_laws (c := c) loc g T P par x i order labels.get book.get.symm
    ht h hl hb hp hu
  let R := fromSquare (c := c) loc g T P par x i order labels.get book.get.symm laws
  have hw := alphabet_bound labels slots letters c _ hk
  rw [hs] at hw
  obtain ⟨pad,hpad⟩ := pad_square q A B M J L hL I.two_le_N hr hr' hw
  change bitBound book.size + pad = width I.N base L at hpad
  have hr₀ := (Nat.lt_two_pow_self (n := r)).le.trans hr
  have hcount : s+1 = Fintype.card G := he.trans sites.size_eq
  refine ⟨makeCore I R pad (entry A B r) (delta u),rfl,hcount,hpad,?_,?_,?_⟩
  · change (s+1)*(bitBound book.size+pad) ≤ _
    rw [hcount,hpad]
    have hn : 1 ≤ bitBound I.N := Nat.clog_pos (by decide) (by omega)
    have hw' : bitBound I.N+base ≤ (1+base)*bitBound I.N := by nlinarith
    unfold width
    refine (Nat.mul_le_mul (hg.trans (Nat.mul_le_mul hr
      (Nat.pow_le_pow_left (logarithmic I.two_le_N hr) 9)))
      (Nat.pow_le_pow_left hw' L)).trans_eq ?_
    rw [pow_add,mul_pow,mul_pow]
    ring
  · apply certified I R hR
    simp only [Raw.cost,R,fromSquare,check_count,max_self,Fintype.card_prod,hs,
      labels.size_eq]
    have hcost := charges (Fintype.card V*Fintype.card D) (Fintype.card V*(a+a))
      A B M J base L (hg.trans (Nat.mul_le_mul hr (Nat.pow_le_pow_left hr₀ 9)))
      hr₀ (Macro.label_size I).2 (Nat.add_le_add_right (Nat.mul_le_mul_left J hr₀) 1) hpad.le
    simpa only [cost,q,Fintype.card_prod] using hcost
  · exact ⟨G,V × D,inferInstance,inferInstance,R.sites,R.moves,
      R.localStep pad (entry A B r) ⌈delta u/2 * Fintype.card (V × D)⌉₊,
      rfl,R.local_rounds pad (entry A B r) hR⟩

end
end PcpForPpad.Outer.Evolution
