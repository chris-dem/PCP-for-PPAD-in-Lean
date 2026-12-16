import PcpForPpadFormalizationAndCleanup.Outer.Codes.Interface

namespace PcpForPpad.Outer.Program
open Walk Finset
noncomputable section

/-- A systematic line and its matching line, indexed by the same label.
The true side is the side containing the systematic symbols.
Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
abbrev Line (G D U K : Type) := Bool → D → G → U → K

variable {G D K U W : Type} [Field K] [Fintype D]
  (P : Walk G D) (T : D → (U → K) ≃ₗ[K] (U → K)) (C : Bool → LocalCode D K)
  (J : Set D)

/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
def Certifies (x : Line G D U K) (f : G → U → K) :=
  (∀ b k, (C b).joint (fun i => x b i k)) ∧
  (∀ i k, x false i (P i k) = T i (x true i k)) ∧
  ∀ i ∈ J, x true i = f

/-- Auxiliary. -/
def pairLine (x : Line G D U K) : Packed G D (U → K) := fun k s i => x (front s) i k

/-- Auxiliary. -/
def failed (x y : Line G D U K) : Set G := {k | ∃ b i, x b i k ≠ y b i k}

variable {P T C J} {x y : Line G D U K} {f g : G → U → K}

/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem Certifies.exact (h : Certifies P T C J x f) :
    (checkedAxis P (fun i => (T i).toEquiv) C).Exact (pairLine x) := by
  refine ⟨fun k s => h.1 _ _,?_⟩
  intro k s
  funext i
  simp only [Axis.suggest,Axis.pull,Axis.walk,checkedAxis,pairLine,front_opposite]
  cases front s
  · simpa [back] using (h.2.1 i ((P i).symm k)).symm
  · simp [h.2.1]

/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem Certifies.combine (hx : Certifies P T C J x f) (hy : Certifies P T C J y g) (a b : K) :
    Certifies P T C J (a • x + b • y) (a • f + b • g) := by
  refine ⟨?_,?_,?_⟩
  · intro s k u row hr
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
    simp_rw [mul_left_comm (row _) a, mul_left_comm (row _) b,← mul_sum,
      hx.1 s k u row hr,hy.1 s k u row hr,mul_zero,add_zero]
  · intro i k
    simp only [Pi.add_apply,Pi.smul_apply,hx.2.1,hy.2.1,map_add,map_smul]
  · intro i hi
    simp only [Pi.add_apply,Pi.smul_apply,hx.2.2 i hi,hy.2.2 i hi]

/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem Certifies.pull (hx : Certifies P T C J x f) (e : Equiv.Perm G)
    (h : ∀ i, Function.Commute e (P i)) :
    Certifies P T C J (fun b i k => x b i (e k)) (f ∘ e) :=
  ⟨fun b k => hx.1 b _,fun i k => by simp only [h i k,hx.2.1],
    fun i hi => funext fun k => congrFun (hx.2.2 i hi) (e k)⟩

/-- Covariance, rather than a scalar pointwise multiplier, is the
condition needed to keep the shared edge equations.
Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem Certifies.map (hx : Certifies P T C J x f)
    (S : D → (W → K) ≃ₗ[K] (W → K)) (F : G → (U → K) →ₗ[K] (W → K))
    (h : ∀ i k z, F (P i k) (T i z) = S i (F k z)) :
    Certifies P S C J (fun b i k => F k (x b i k)) (fun k => F k (f k)) := by
  refine ⟨?_,fun i k => by simp only [hx.2.1,h],fun i hi => by simp only [hx.2.2 i hi]⟩
  intro b k w r hr
  have he : ∑ i, r i • x b i k = 0 := by
    funext u
    simpa using hx.1 b k u r hr
  have ht := congrArg (F k) he
  rw [map_sum,map_zero] at ht
  simpa using congrFun ht w

/-- Paper: `lem:program-lines`.

[Final Version, Certified operations, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem Certifies.gap [Fintype G] [Nonempty G] [Nonempty D] {l δ : ℝ}
    (hx : Certifies P T C J x f) (hy : Certifies P T C J y g)
    (hp : P.Contracts l) (hl : 0 ≤ l) (hd : ∀ b, Separated (C b).valid δ)
    (hj : J.Nonempty) (ne : f ≠ g) : (δ-l)/4 ≤ density (failed x y) := by
  obtain ⟨i,hi⟩ := hj
  have hn : pairLine x ≠ pairLine y := by
    intro he
    apply ne
    rw [← hx.2.2 i hi,← hy.2.2 i hi]
    exact funext fun k => congrFun (congrFun (congrFun he k) 0) i
  let A := checkedAxis P (fun i => (T i).toEquiv) C
  have hc : ∀ b, Separated (A.checks b) δ := fun b => joint_distance (hd b)
  have he := Axis.support_gap A hp hl hc hx.exact hy.exact hn
  apply he.2.trans
  apply density_mono
  intro k hk
  change pairLine x k ≠ pairLine y k at hk
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hk
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hs
  exact ⟨front s,j,hj⟩

end
end PcpForPpad.Outer.Program
