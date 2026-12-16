import PcpForPpadFormalizationAndCleanup.Macrograph.Interface

namespace PcpForPpad.Outer.Evolution
variable {k : ℕ} (d : ℕ) (g : PathData k)

/-- One mode bit and d microclock bits. The post half is ordered backwards.
Paper: `lem:extended-path`.

[Final Version, Extended graph, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
def split (k d : ℕ) : Word (k+(d+1)) ≃ Word k × Fin (2^(d+1)) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) ((Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans
        finFunctionFinEquiv)))

/-- Auxiliary. -/
def join (x : Word k) (i : Fin (2^(d+1))) := (split k d).symm (x,i)

/-- Auxiliary. -/
def last : Fin (2^(d+1)) := ⟨2^(d+1)-1,by have := Nat.two_pow_pos (d+1); omega⟩

lemma long : 1 < (2:ℕ)^(d+1) := one_lt_pow₀ (by decide) (by omega)

/-- Auxiliary. -/
def ahead (x : Word k) (i : Fin (2^(d+1))) :=
  if hi : i.val+1 < 2^(d+1) then some (join d x ⟨i.val+1,hi⟩)
  else (g.next x).map (fun y => join d y 0)

/-- Auxiliary. -/
def behind (x : Word k) (i : Fin (2^(d+1))) :=
  if i.val = 0 then (g.prev x).map (fun y => join d y (last d))
  else some (join d x ⟨i.val-1,by omega⟩)

/-- Paper: `lem:extended-path`.

[Final Version, Extended graph, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
def extend : PathData (k+(d+1)) where
  valid w := g.valid (split k d w).1
  source := join d g.source 0
  next w := ahead d g (split k d w).1 (split k d w).2
  prev w := behind d g (split k d w).1 (split k d w).2

@[simp] lemma unpack (x : Word k) (i : Fin (2^(d+1))) :
    split k d (join d x i) = (x,i) := Equiv.apply_symm_apply ..

lemma joined (w : Word (k+(d+1))) : ∃ x i, w = join d x i :=
  ⟨_,_,((split k d).symm_apply_apply w).symm⟩

/-- Paper: `lem:extended-path`.

[Final Version, Extended graph, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem paths (h : PathLaws g) : PathLaws (extend d g) := by
  refine ⟨by simp [extend,h.source_valid],by simp [extend,behind,h.start],
    by simp [extend,ahead],?_,?_⟩
  · intro u v
    obtain ⟨x,i,rfl⟩ := joined d u
    simp only [extend,unpack]
    intro hx he
    unfold ahead at he
    split at he
    · obtain rfl := Option.some.inj he
      simp [unpack,hx,behind]
    · rename_i hi
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨hv,hp⟩ := h.forward _ _ hx hy
      have hl : last d = i := Fin.ext (by simp only [last]; omega)
      simp [unpack,hv,behind,hp,hl]
  · intro u v
    obtain ⟨x,i,rfl⟩ := joined d v
    simp only [extend,unpack]
    intro hx he
    unfold behind at he
    split at he
    · rename_i hi
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨hv,hp⟩ := h.backward _ _ hx hy
      have hl : ¬(last d).val + 1 < 2^(d+1) := by simp only [last]; omega
      have hz : i = 0 := Fin.ext hi
      simp [unpack,hv,ahead,hp,hl,hz]
    · rename_i hi
      obtain rfl := Option.some.inj he
      have hl : i.val - 1 + 1 = i.val := by omega
      simp [unpack,hx,ahead,hl]

/-- Paper: `lem:extended-path`.

[Final Version, Extended graph, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem endpoint (h : PathLaws g) (w : Word (k+(d+1))) (hw : (extend d g).endpoint w) :
    g.endpoint (split k d w).1 := by
  obtain ⟨x,i,rfl⟩ := joined d w
  simp only [PathData.endpoint,extend,unpack] at hw ⊢
  obtain ⟨hv,hn,hp|hp⟩ := hw
  · unfold behind at hp
    split at hp
    · rename_i hi
      have hz : i = 0 := Fin.ext hi
      exact ⟨hv,fun he => hn (by rw [he,hz]),Or.inl (by simpa using hp)⟩
    contradiction
  · unfold ahead at hp
    split at hp
    · contradiction
    have hm : g.next x = none := by simpa using hp
    refine ⟨hv,?_,Or.inr hm⟩
    rintro rfl
    have := h.outgoing
    simp [hm] at this


/-- The extra mode bit prevents isolated vertices even at the smallest clock.
Paper: `lem:extended-path`.

[Final Version, Extended graph, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem degrees (w : Word (k+(d+1))) :
    (extend d g).next w ≠ some w ∧
    ((extend d g).next w ≠ none ∨ (extend d g).prev w ≠ none) := by
  obtain ⟨x,i,rfl⟩ := joined d w
  simp only [extend,unpack]
  have hl := long d
  constructor
  · intro he
    unfold ahead at he
    split at he
    · have h := congrArg (fun w => (split k d w).2.val) (Option.some.inj he)
      simp [unpack] at h
    · obtain ⟨y,_,hey⟩ := Option.map_eq_some_iff.mp he
      have h := congrArg (fun w => (split k d w).2.val) hey
      simp only [unpack,Fin.val_zero] at h
      omega
  · by_cases hi : i.val = 0
    · left
      simp [ahead,hi,hl]
    · right
      simp [behind,hi]

/-- Paper: `lem:extended-path`.

[Final Version, Extended graph, p. 34](../../../paper/PCP-for-PPAD-final.pdf#page=34) -/
theorem solution {n : ℕ} (I : EOLCircuitInstance n) (hp : I.Promise)
    (w : Word (Macro.bits I+(d+1))) (hw : (extend d (Macro.graph I)).endpoint w) :
    I.IsSolution (Macro.extract I (split (Macro.bits I) d w).1).ret :=
  Macro.extract_solution I hp _ (endpoint d _ (Macro.paths I hp) w hw)

end PcpForPpad.Outer.Evolution
