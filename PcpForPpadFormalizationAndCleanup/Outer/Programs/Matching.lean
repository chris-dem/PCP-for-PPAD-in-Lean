import PcpForPpadFormalizationAndCleanup.Outer.Programs.Routing

namespace PcpForPpad.Outer.Program
open Finset
variable {A : Type} [Fintype A]

/-- Every subset of input pairs sends twice its size in distinct items
into its neighboring output pairs. Hall's condition follows by counting.
Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem match_pairs (p : Equiv.Perm (Fin 2 × A)) :
    ∃ (f : Equiv.Perm A) (a : A → Fin 2), ∀ i, (p (a i,i)).2 = f i := by
  classical
  let t (i : A) := univ.image fun b => (p (b,i)).2
  have hc (s : Finset A) : s.card ≤ (s.biUnion t).card := by
    have hs : ((univ ×ˢ s).image p) ⊆ univ ×ˢ s.biUnion t := by
      intro x hx
      obtain ⟨⟨b,i⟩,hi,rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_univ _,mem_biUnion.mpr
        ⟨i,(mem_product.mp hi).2,mem_image.mpr ⟨b,mem_univ _,rfl⟩⟩⟩
    have hh := card_le_card hs
    rw [card_image_of_injective _ p.injective,card_product,card_product,card_univ,
      Fintype.card_fin] at hh
    omega
  obtain ⟨f,hf,ha⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hc
  have hm (i : A) : ∃ b, (p (b,i)).2 = f i := by
    obtain ⟨b,_,h⟩ := mem_image.mp (ha i)
    exact ⟨b,h⟩
  choose a he using hm
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),a,he⟩

omit [Fintype A] in
lemma xor_cancel (a b : Fin 2) : a+b+b = a :=
  (show ∀ x y : Fin 2, x+y+y = x by decide) a b

/-- Auxiliary. -/
def switches (a : A → Fin 2) : Equiv.Perm (Fin 2 × A) where
  toFun x := (x.1 + a x.2,x.2)
  invFun x := (x.1 + a x.2,x.2)
  left_inv _ := Prod.ext (xor_cancel ..) rfl
  right_inv _ := Prod.ext (xor_cancel ..) rfl

/-- Two layers of pair switches separate a permutation into two
independent smaller permutations. This includes parallel edges.
Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem factor (p : Equiv.Perm (Fin 2 × A)) :
    ∃ (a b : A → Fin 2) (q : Fin 2 → Equiv.Perm A), ∀ i j,
      p (i,j) = switches b (i+a j, q (i+a j) j) := by
  obtain ⟨f,a,ha⟩ := match_pairs p
  let b := fun i => (p (a (f.symm i),f.symm i)).1
  let z := ((switches a).trans p).trans (switches b)
  have he (j) : z (0,j) = (0,f j) := by
    simp [z,switches,ha,b]
    exact (show ∀ x : Fin 2, x+x = 0 by decide) _
  have hh (i : Fin 2) (j : A) : (z (i,j)).1 = i := by
    by_cases h : i = 0
    · simp [h,he]
    by_contra hn
    have hz : (z (i,j)).1 = 0 := by omega
    have hu : z (i,j) = z (0,f.symm (z (i,j)).2) := by rw [he,f.apply_symm_apply]; exact Prod.ext hz rfl
    exact h (congrArg Prod.fst (z.injective hu))
  have hi (i : Fin 2) : Function.Injective (fun j => (z (i,j)).2) := by
    intro x y he
    exact congrArg Prod.snd (z.injective (Prod.ext ((hh i x).trans (hh i y).symm) he))
  refine ⟨a,b,fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hi i)),?_⟩
  intro i j
  change _ = switches b (i + a j,(z (i + a j,j)).2)
  have hu : (i+a j,(z (i+a j,j)).2) = z (i+a j,j) := Prod.ext (hh _ _).symm rfl
  rw [hu]
  change _ = (switches b).symm (switches b (p (switches a (i+a j,j))))
  rw [Equiv.symm_apply_apply]
  simp [switches,xor_cancel]

end PcpForPpad.Outer.Program
