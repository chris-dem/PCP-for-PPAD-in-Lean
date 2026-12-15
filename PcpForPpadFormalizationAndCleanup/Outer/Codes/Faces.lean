import PcpForPpadFormalizationAndCleanup.Outer.Codes.Presentation

namespace PcpForPpad.Outer
open Walk Finset
noncomputable section

variable {V D U K G : Type} [Field K] [Group G] {c : ℕ}
variable (g : (V × D) → G) (T : Bool → (V × D) → (U → K) ≃ₗ[K] (U → K))
  (L : Bool → Bool → LocalCode (V × D) K)
  (ht : ∀ i j, Function.Commute (T true i) (T false j))

/-- Auxiliary. -/
def layerMap (a b : Bool) (i : (V × D)) := transportEntry a g T b i.2 i.1

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
def draw (w : (V × D) → (V × D) → (G → U → K)) : Grid G (V × D) U K := fun v i j =>
  layerMap g T true (low true v.1) i (layerMap g T false (low false v.1) j (w i j)) v.2

/-- Auxiliary. -/
def face (z : Grid G (V × D) U K) : (V × D) → (V × D) → (G → U → K) := fun i j k => z (0,k) i j

include ht in
lemma draw_other (w : (V × D) → (V × D) → (G → U → K)) (s : Part) (i j : (V × D)) (k : G) :
    draw g T w (s,k) i j =
      layerMap g T false (low false s) j (layerMap g T true (low true s) i (w i j)) k :=
  congrFun (transport_commutes g T ht _ _ i.2 j.2 i.1 j.1 (w i j)) k

lemma edge_read (a b : Bool) (i : (V × D)) (f : (G → U → K)) (k : G) :
    layerMap g T a b i f k = signedStep b (T a i)
      (layerMap g T a (!b) i f (if b then
        (if a then g i * k else k * g i) else
        (if a then (g i)⁻¹ * k else k * (g i)⁻¹))) := by
  cases b
  · cases a <;> rfl
  · cases a <;> simp [layerMap,transportEntry,translateSites,signedStep]

include ht in
lemma draw_edges (w : (V × D) → (V × D) → (G → U → K)) (v : Part × G) :
    let S := cayleySquare g T L ht
    (∀ i, draw g T w v i = S.A.suggest (draw g T w) v i) ∧
    ∀ j, transpose (draw g T w v) j = S.B.suggest (transposed (draw g T w)) v j := by
  rcases v with ⟨s,k⟩
  constructor
  · intro i
    funext j
    have e := edge_read g T true (low true s) i (layerMap g T false (low false s) j (w i j)) k
    fin_cases s <;> exact e
  · intro j
    funext i
    change draw g T w (s,k) i j =
      signedStep (low false s) (T false j) (draw g T w
        (turn false s, (if low false s then cayley g else (cayley g).back) j k) i j)
    rw [draw_other g T ht,draw_other g T ht]
    have e := edge_read g T false (low false s) j (layerMap g T true (low true s) i (w i j)) k
    fin_cases s <;> exact e

variable [Fintype V] [Fintype D]

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem reconstruct (z : Grid G (V × D) U K) (hz : (cayleySquare g T L ht).Exact z) :
    draw g T (face z) = z := by
  obtain ⟨ha,hb⟩ := Square.directions _ hz
  funext ⟨s,k⟩ i j
  have b (v : G) : layerMap g T false false j (face z i j) v = z (1,v) i j :=
    (congrFun ((hb (1,v)).2 j) i).symm
  fin_cases s
  · rfl
  · exact b _
  · exact (congrFun ((ha (2,k)).2 i) j).symm
  · change T true i (layerMap g T false false j (face z i j) ((g i)⁻¹*k)) = z (3,k) i j
    rw [b]
    exact (congrFun ((ha (3,k)).2 i) j).symm

omit [Group G] in
lemma valid_map (C : LocalCode (V × D) K) (A : (G → U → K) ≃ₗ[K] (G → U → K))
    (y : (V × D) → (G → U → K)) (h : ∀ k, C.joint fun i => y i k) (k : G) :
    C.joint fun i => A (y i) k := by
  intro u r hr
  have hz : ∑ i, r i • y i = 0 := by
    funext v t
    simpa using h v t r hr
  have he := congrArg A hz
  rw [map_sum,map_zero] at he
  simpa using congrFun (congrFun he k) u

variable [DecidableEq V] [DecidableEq D] (P : Walk V D) (par : Tag c ↪ D) (x : Variables c D → K)

/-- Auxiliary. -/
def splitFace (w : (V × D) → (V × D) → (G → U → K)) := fun i j => w (position par i) (position par j)

/-- Auxiliary. -/
def layers (w : (V × D) → (V × D) → (G → U → K)) :=
  (∀ i b k, (localChecks P x false b).joint
    fun j => layerMap g T false b j (w i j) k) ∧
  (∀ j b k, (localChecks P x true b).joint
    fun i => layerMap g T true b i (w i j) k)

/-- Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem full_iff (w : (V × D) → (V × D) → (G → U → K)) :
    (encoder g T P par x).Full (splitFace par w) ↔ layers g T P x w := by
  have a (j : (V × D)) := check_local par P x (transportEntry true g T) true (fun i => w i j)
  have b (i : (V × D)) := check_local par P x (transportEntry false g T) false (w i)
  constructor
  · rintro ⟨h,h'⟩
    constructor
    · intro i
      obtain ⟨i,rfl⟩ := (position par).surjective i
      exact (b _).mp (h i)
    · intro j
      obtain ⟨j,rfl⟩ := (position par).surjective j
      exact (a _).mp (h' j)
  · rintro ⟨h,h'⟩
    exact ⟨fun i => (b _).mpr (h _),fun j => (a _).mpr (h' _)⟩

end
end PcpForPpad.Outer
