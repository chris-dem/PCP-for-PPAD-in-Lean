import PcpForPpadFormalizationAndCleanup.Problems

namespace PcpForPpad

variable {V W : Type} {n m : ℕ}

/-- Auxiliary. -/
def Gate.wire (f : V → W) : Gate ℚ V → Gate ℚ W
  | .const q z => .const q (f z)
  | .scale q a z => .scale q (f a) (f z)
  | .copy a z => .copy (f a) (f z)
  | .add a b z => .add (f a) (f b) (f z)
  | .sub a b z => .sub (f a) (f b) (f z)
  | .less a b z => .less (f a) (f b) (f z)
  | .or a b z => .or (f a) (f b) (f z)
  | .and a b z => .and (f a) (f b) (f z)
  | .not a z => .not (f a) (f z)

@[simp] lemma Gate.out_wire (f : V → W) (g : Gate ℚ V) : (g.wire f).out = f g.out := by
  cases g <;> rfl

/-- Paper: `lem:builder`.

[Final Version, Wiring with feedback, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem Gate.wire_sat (f : V → W) (x : W → ℝ) (ε : ℝ) (g : Gate ℚ V) :
    (g.wire f).toReal.Sat ε x ↔ g.toReal.Sat ε (x ∘ f) := by cases g <;> rfl

/-- A partially wired circuit. Unowned addresses may already be read.
Paper: `lem:builder`.

[Final Version, Wiring with feedback, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
structure Builder (n : ℕ) where
  gates : List (Gate ℚ (Fin n)) := []
  params : ∀ g ∈ gates, ∀ q ∈ g.params, 0 ≤ q ∧ q ≤ 1 := by simp
  unique : (gates.map Gate.out).Nodup := by simp

namespace Builder

/-- Auxiliary. -/
def rename (b : Builder n) (f : Fin n ↪ Fin m) : Builder m where
  gates := b.gates.map (Gate.wire f)
  params := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    rw [show (a.wire f).params = a.params by cases a <;> rfl]
    exact b.params _ ha
  unique := by
    have e : Gate.out ∘ Gate.wire f = f ∘ Gate.out := by
      funext a; cases a <;> rfl
    rw [List.map_map, e, ← List.map_map]
    exact b.unique.map f.injective

/-- Allocate a block of m fresh nodes before assigning any of its outputs.
Paper: `lem:builder`.

[Final Version, Wiring with feedback, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
def reserve (b : Builder n) (m : ℕ) : Builder (n + m) :=
  b.rename ⟨Fin.castAdd m, Fin.castAdd_injective _ _⟩

/-- Auxiliary. -/
def merge (a b : Builder n) (h : List.Disjoint (a.gates.map Gate.out) (b.gates.map Gate.out)) :
    Builder n where
  gates := a.gates ++ b.gates
  params := by
    intro g hg
    exact (List.mem_append.mp hg).elim (a.params _) (b.params _)
  unique := by rw [List.map_append, List.nodup_append]; exact ⟨a.unique,b.unique,fun _ ha _ hb e => h ha (e ▸ hb)⟩

/-- Auxiliary. -/
def emit (a : Builder n) (g : Gate ℚ (Fin n)) (hp : ∀ q ∈ g.params, 0 ≤ q ∧ q ≤ 1)
    (fresh : g.out ∉ a.gates.map Gate.out) : Builder n :=
  a.merge ⟨[g], by simpa using hp, by simp⟩ (by simp [fresh])

/-- Paper: `lem:builder`.

[Final Version, Wiring with feedback, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
def parallel (a : Builder n) (b : Builder m) : Builder (n + m) :=
  (a.reserve m).merge (b.rename ⟨Fin.natAdd n, Fin.natAdd_injective _ _⟩) (by
    intro z hz hz'
    simp [reserve, rename] at hz hz'
    obtain ⟨g,_,rfl⟩ := hz
    obtain ⟨k,_,he⟩ := hz'
    simp [Fin.ext_iff] at he; omega)

/-- Paper: `lem:builder`.

[Final Version, Wiring with feedback, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem counts (a : Builder n) (b : Builder m) :
    (a.reserve m).gates.length = a.gates.length ∧
    (a.parallel b).gates.length = a.gates.length + b.gates.length := by
  simp [parallel, merge, reserve, rename]

/-- Paper: `lem:builder`.

[Final Version, Wiring with feedback, p. 11](../../paper/PCP-for-PPAD-final.pdf#page=11) -/
theorem count_emit (a : Builder n) (g : Gate ℚ (Fin n)) (hp fresh) :
    (a.emit g hp fresh).gates.length = a.gates.length + 1 := by simp [emit, merge]

/-- Auxiliary. -/
def finish (b : Builder n) (h : b.gates ≠ []) : GCircuit :=
  ⟨n,b.gates,h,b.params,b.unique⟩

end Builder
end PcpForPpad
