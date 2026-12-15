import PcpForPpadFormalizationAndCleanup.Outer.Codes.Equivalence

namespace PcpForPpad.Outer
open Walk Finset
noncomputable section

variable {V D U K G : Type} [Field K] [Group G] {c : ℕ}
  (g : V × D → G) (T : Bool → V × D → (U → K) ≃ₗ[K] (U → K))
  (ht : ∀ i j, Function.Commute (T true i) (T false j))
  [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
  (P : Walk V D) (par : Tag c ↪ D) (x : Variables c D → K)

local notation "E" => (V × D)
local notation "Y" => (G → U → K)
local notation "S" => (cayleySquare g T (localChecks P x) ht)
local notation "A" => (encoder g T P par x)

variable (laws : (encoder g T P par x).OuterCodeLaws)

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem complete_test (y : Y) :
    (S).jointReject (information par) (packedEncode g T P par x laws y) = ∅ := by
  let w := joinFace par ((A).encode laws y)
  have col (i : E) (j k : Info (V := V) par) :
      w i (position par (.inl j)) = w i (position par (.inl k)) := by
    simp only [w,joinFace,Equiv.symm_apply_apply]
    rfl
  have row (j : E) (i k : Info (V := V) par) :
      w (position par (.inl i)) j = w (position par (.inl k)) j := by
    simp only [w,joinFace,Equiv.symm_apply_apply]
    simp only [OuterCode.encode,LinearMap.coe_mk,AddHom.coe_mk]
    rw [OuterCode.orders]
    rfl
  apply Set.eq_empty_of_forall_notMem
  intro v hv
  rcases hv with ⟨s,hs⟩|⟨s,hs,j,⟨j,rfl⟩,k,⟨k,rfl⟩,hne⟩|⟨s,hs,i,⟨i,rfl⟩,k,⟨k,rfl⟩,hne⟩
  · exact packed_valid g T ht P par x laws y _ hs
  · apply hne
    funext i
    change draw g T w (s,v) i (position par (.inl j)) =
      draw g T w (s,v) i (position par (.inl k))
    have hb : low false s = true := by rcases hs with rfl|rfl <;> rfl
    simp only [draw,hb,col i j k]
    rfl
  · apply hne
    funext j
    change draw g T w (s,v) (position par (.inl i)) j =
      draw g T w (s,v) (position par (.inl k)) j
    have ha : low true s = true := by rcases hs with rfl|rfl <;> rfl
    rw [draw_other g T ht,draw_other g T ht,ha,row j i k]
    rfl

omit [Group G] [DecidableEq V] [DecidableEq D] in
/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem rate [Fintype G] [Fintype U] :
    Module.finrank K (Grid G E U K) =
      4 * (Fintype.card E)^2 * Module.finrank K Y := by
  simp [Grid,Table,Module.finrank_pi_fintype,Part]
  ring

variable [Nonempty V] [Nonempty D] [Fintype G]

/-- Joint testing of the actual duplicated systematic code with a bound
independent of the entry dimension.
Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem code_proximity [Nonempty (Info (V := V) par)] {l u : ℝ}
    (hp : P.Contracts u) (hu : 0 ≤ u) (hb : u < 1/10000)
    (hc : c = Fintype.card D / 16) (hm : ∀ b, FullMinors (scalarMatrix x b))
    (hg : (cayley g).Contracts l) (hl : 0 ≤ l)
    (hl' : l ≤ 1/(8 * agreementConstant (Fintype.card D) (delta u)))
    (z : Grid G E U K) :
    let C := agreementConstant (Fintype.card D) (delta u)
    let θ := density ((S).jointReject (information par) z)
    θ < 1/(64*C*Fintype.card E) →
    (1+4*(1+4*Fintype.card E))*θ < (delta u-l)/4 →
    ∃ y, Square.dist z (packedEncode g T P par x laws y) ≤ 4*(1+4*Fintype.card E)*θ := by
  intro C θ hs hs'
  have ha (s : Part) : (((S).A).step s).Contracts l := by
    change (if low true s then leftCayley g else (leftCayley g).back).Contracts l
    split
    · exact left_contracts hg
    · exact (left_contracts hg).back
  have hb' (s : Part) : ((S).B.step s).Contracts l := by
    change (if low false s then cayley g else (cayley g).back).Contracts l
    split
    · exact hg
    · exact hg.back
  have hδ : 0 < delta u := by unfold delta; linarith
  have hC : 0 < C := by unfold C agreementConstant; positivity
  obtain ⟨w,hw,he,hd⟩ := (S).duplicate_proximity (information par) hC hl hl' ha hb'
    (fun s => checks_agree hp hu hc hm hb (low true s) (low false s))
    (fun s => checks_distance hp hu hc hm true (low true s))
    (fun s => checks_distance hp hu hc hm false (low false s)) z hs hs'
  obtain ⟨y,rfl⟩ := accepted_encoding g T ht P par x laws w hw he
  exact ⟨y,hd⟩

end
end PcpForPpad.Outer
