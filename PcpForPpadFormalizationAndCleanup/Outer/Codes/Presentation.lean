import PcpForPpadFormalizationAndCleanup.Outer.Codes.Assembly

namespace PcpForPpad.Outer
open Walk Finset
noncomputable section

variable {V D U K G : Type} [Field K] {c : ℕ}
  (par : Tag c ↪ D)

/-- Auxiliary. -/
abbrev Info := {d : D // d ∉ Set.range par} × V

/-- Auxiliary. -/
abbrev Pos := Info (V := V) par ⊕ Tag c × V

/-- Auxiliary. -/
def position : Pos (V := V) par ≃ V × D :=
  Equiv.ofBijective (Sum.elim (fun i => (i.2,i.1.val)) (fun j => (j.2,par j.1))) (by
    constructor
    · rintro (⟨i,v⟩|⟨j,v⟩) (⟨k,w⟩|⟨l,w⟩) he <;> simp only [Sum.elim_inl,
        Sum.elim_inr,Prod.mk.injEq] at he
      · rw [Subtype.ext he.2,he.1]
      · exact False.elim (i.property ⟨l,he.2.symm⟩)
      · exact False.elim (k.property ⟨j,he.2⟩)
      · rw [par.injective he.2,he.1]
    · rintro ⟨v,d⟩
      by_cases h : d ∈ Set.range par
      · obtain ⟨i,rfl⟩ := h
        exact ⟨.inr (i,v),rfl⟩
      · exact ⟨.inl (⟨d,h⟩,v),rfl⟩)

variable [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  (P : Walk V D) (x : Variables c D → K)
  (τ : Bool → D → V → (G → U → K) ≃ₗ[K] (G → U → K))

lemma check_value (a b s : Bool) (v : V) (r : Fin c)
    (y : V × D → G → U → K) :
    (system a (origin P) τ par x).check (y ∘ position par) ((b,s,r),v) =
      ∑ i, x (a,(b,s,r),i) • τ b i (origin P i s v) (y (origin P i s v,i)) := by
  let f := fun j : V × D =>
    if origin P j.2 s v = j.1 then x (a,(b,s,r),j.2) • τ b j.2 j.1 (y j) else 0
  trans ∑ j, f j
  · rw [← Equiv.sum_comp (position par) f]
    apply sum_congr rfl
    rintro (i|i) _
    all_goals
      have ev (p : Prop) [Decidable p] (t : K) (A : (G → U → K) ≃ₗ[K] (G → U → K))
          (z : G → U → K) :
          (if p then t • A.toLinearMap else 0) z = if p then t • A z else 0 := by
        split <;> rfl
      simp only [system,Function.comp_apply,ev]
      rfl
  · rw [Fintype.sum_prod_type,sum_comm]
    simp [f]

/-- After eliminating the matching edges, the scalar equations are
exactly the two sets of star checks at every site and part.
Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem check_local (a : Bool) (y : V × D → G → U → K) :
    (system a (origin P) τ par x).check (y ∘ position par) = 0 ↔
      ∀ b k, (localChecks P x a b).joint
        (fun i => τ b i.2 i.1 (y i) k) := by
  have eq (b s : Bool) (v : V) (r : Fin c) (k : G) (u : U) :
      (system a (origin P) τ par x).check (y ∘ position par) ((b,s,r),v) k u =
      ∑ i, x (a,(b,s,r),i) * τ b i (origin P i s v) (y (origin P i s v,i)) k u := by
    rw [check_value]
    simp
  constructor
  · intro h b k u
    rw [localChecks,LocalCode.edge_valid]
    constructor <;> intro v <;> rw [star_valid] <;> intro r
    · rw [h] at eq
      exact (eq b false v r k u).symm
    · rw [h] at eq
      exact (eq b true v r k u).symm
  · intro h
    funext ⟨⟨b,s,r⟩,v⟩ k u
    rw [eq]
    have hh := (LocalCode.edge_valid _ _ _ _).mp (h b k u)
    cases s
    · exact (star_valid _ _).mp (hh.1 v) r
    · exact (star_valid _ _).mp (hh.2 v) r

end
end PcpForPpad.Outer
