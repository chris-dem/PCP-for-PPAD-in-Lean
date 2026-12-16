import PcpForPpadFormalizationAndCleanup.Outer.Programs.Queries

namespace PcpForPpad.Outer.Program
open Walk Finset
variable {G D : Type} [Fintype G] [Nonempty G] [Fintype D] [Nonempty D]
  (P : Walk G D) {l : ℝ}

/-- Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem escape (h : P.Contracts l) (hl : 0 ≤ l) (hu : l < 1)
    (S : Set G) (hp : 0 < density S) (hs : density S < 1) :
    ∃ k ∈ S, ∃ d, P d k ∉ S := by
  by_contra! hc
  have he (k : G) : hit S k * P.avg (hit S) k = hit S k := by
    by_cases hk : k ∈ S
    · simp [avg,hit,hk,hc k hk]
    · simp [hit,hk]
  have hb := h.bilinear hl (hit S) (hit S)
  simp_rw [he,Real.sqrt_mul_self (spread_pos _),spread_hit] at hb
  change |density S - density S * density S| ≤ _ at hb
  have ha := mul_lt_mul_of_pos_right hu (mul_pos hp (sub_pos.mpr hs))
  linarith [le_abs_self (density S - density S * density S)]

/-- Auxiliary. -/
def follow (k : G) (w : List D) := w.foldl (fun u d => P d u) k

/-- All pulls along the small-group Cayley walk have short stored paths.
Paper: `lem:outer-fill`.

[Final Version, Reversible filling, p. 32](../../../paper/PCP-for-PPAD-final.pdf#page=32) -/
theorem short_path (h : P.Contracts l) (hl : 0 ≤ l) (hu : l < 1) (k y : G) :
    ∃ w : List D, w.length < Fintype.card G ∧ follow P k w = y := by
  classical
  let S (t : ℕ) := {u | ∃ w : List D, w.length ≤ t ∧ follow P k w = u}
  let A (t : ℕ) := univ.filter (· ∈ S t)
  have size (t : ℕ) (ht : t < Fintype.card G) : t < (A t).card := by
    induction t with
    | zero => exact card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,[],le_rfl,rfl⟩⟩
    | succ t ih =>
      have hi := ih (by omega)
      have sub : A t ⊆ A (t+1) := by
        intro a ha
        obtain ⟨hm,w,hw,rfl⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨hm,w,by omega,rfl⟩
      by_cases he : (A t).card < Fintype.card G
      · have hd : density (S t) = (A t).card / (Fintype.card G : ℝ) := density_card _
        have hn : 0 < (Fintype.card G : ℝ) := by positivity
        have hp : 0 < density (S t) := by rw [hd]; exact div_pos (by exact_mod_cast Nat.zero_lt_of_lt hi) hn
        have hs : density (S t) < 1 := by rw [hd,div_lt_one hn]; exact_mod_cast he
        obtain ⟨_,⟨w,hw,rfl⟩,d,hout⟩ := escape P h hl hu _ hp hs
        have hx : P d (follow P k w) ∈ A (t+1) := by
          refine mem_filter.mpr ⟨mem_univ _,w ++ [d],by simp [hw],?_⟩
          simp [follow]
        exact Nat.succ_lt_succ hi |>.trans_le (card_lt_card
          ⟨sub,fun hback => hout (mem_filter.mp (hback hx)).2⟩)
      · exact ht.trans_le ((le_of_not_gt he).trans (card_le_card sub))
  have hg := Fintype.card_pos (α := G)
  have hb := size (Fintype.card G - 1) (by omega)
  have he : A (Fintype.card G - 1) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  obtain ⟨_,w,hw,hy⟩ := mem_filter.mp (show y ∈ A (Fintype.card G - 1) by simp [he])
  exact ⟨w,by omega,hy⟩

end PcpForPpad.Outer.Program
