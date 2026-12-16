import PcpForPpadFormalizationAndCleanup.Outer.Programs.Modulation

namespace PcpForPpad.Outer.Program
open Finset

/-- Auxiliary. -/
abbrev Address (n : ℕ) := Fin n → Fin 2

/-- Auxiliary. -/
abbrev ArrayK (n : ℕ) (K : Type) := Address n → K

variable {n m : ℕ} {K : Type} [Field K]

/-- Auxiliary. -/
def toggle (i : Fin n) (x : Address n) : Address n :=
  fun j => if j = i then x j + 1 else x j

/-- Straight-line syntax. Composition stores the earlier output once
even when the next expression uses its input repeatedly.
Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
inductive Op (n : ℕ) (K : Type) where
  | keep
  | scale (a : K)
  | weight (i : Fin n) (a : Fin 2 → K)
  | flip (i : Fin n)
  | add (p q : Op n K)
  | seq (p q : Op n K)

namespace Op

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
def run : Op n K → ArrayK n K → ArrayK n K
  | keep, x => x
  | scale a, x => a • x
  | weight i a, x => fun k => a (k i) * x k
  | flip i, x => x ∘ toggle i
  | add p q, x => p.run x + q.run x
  | seq p q, x => q.run (p.run x)

/-- Auxiliary. -/
def size : Op n K → ℕ
  | keep => 0
  | scale _ | weight _ _ | flip _ => 1
  | add p q => p.size + q.size + 1
  | seq p q => p.size + q.size

/-- Auxiliary. -/
def rename (e : Fin n → Fin m) : Op n K → Op m K
  | keep => keep
  | scale a => scale a
  | weight i a => weight (e i) a
  | flip i => flip (e i)
  | add p q => add (p.rename e) (q.rename e)
  | seq p q => seq (p.rename e) (q.rename e)

omit [Field K] in
@[simp] lemma size_rename (e : Fin n → Fin m) (p : Op n K) :
    (p.rename e).size = p.size := by induction p <;> simp_all [rename,size]

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem slice (e : Fin n → Fin m) (u : Address n → Address m)
    (hu : ∀ x i, u x (e i) = x i) (ht : ∀ x i, toggle (e i) (u x) = u (toggle i x))
    (p : Op n K) (f : ArrayK m K) :
    (p.rename e).run f ∘ u = p.run (f ∘ u) := by
  induction p generalizing f with
  | keep | scale => rfl
  | weight i a => funext x; simp [run,rename,hu]
  | flip i => funext x; simp [run,rename,ht]
  | add p q hp hq =>
    funext x
    exact congrArg₂ (· + ·) (congrFun (hp f) x) (congrFun (hq f) x)
  | seq p q hp hq => rw [rename,run,run,hq,hp]

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem linearity (p : Op n K) (a : K) (x y : ArrayK n K) :
    p.run (a • x + y) = a • p.run x + p.run y := by
  induction p generalizing x y with
  | keep | flip => rfl
  | scale | weight => funext k; simp [run]; ring
  | add p q hp hq => simp only [run,hp,hq,smul_add]; abel
  | seq p q hp hq => rw [run,hp,hq]; rfl

/-- Auxiliary. -/
def linear (p : Op n K) : ArrayK n K →ₗ[K] ArrayK n K where
  toFun := p.run
  map_add' x y := by simpa using p.linearity 1 x y
  map_smul' a x := by
    have hz : p.run 0 = 0 := by
      have := p.linearity 1 0 0
      simpa using this.symm
    simpa [hz] using p.linearity a x 0

/-- Auxiliary. -/
def diag (a : Fin n → Fin 2 → K) (l : List (Fin n)) : Op n K :=
  l.foldr (fun i p => seq (weight i (a i)) p) keep

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem diag_run (a : Fin n → Fin 2 → K) (l : List (Fin n)) (f : ArrayK n K) (x : Address n) :
    (diag a l).run f x = (l.map (fun i => a i (x i))).prod * f x := by
  induction l generalizing f with
  | nil => simp [diag,run]
  | cons i l ih =>
    change (diag a l).run ((weight i (a i)).run f) x = _
    rw [ih]
    simp [run,mul_left_comm,mul_assoc]

omit [Field K] in
@[simp] lemma size_diag (a : Fin n → Fin 2 → K) (l : List (Fin n)) :
    (diag a l).size = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change 1 + (diag a l).size = _
    rw [ih,List.length_cons,add_comm]

/-- Auxiliary. -/
def allBits (a : Fin n → Fin 2 → K) := diag a (List.finRange n)

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem allBits_run (a : Fin n → Fin 2 → K) (f : ArrayK n K) (x : Address n) :
    (allBits a).run f x = (∏ i, a i (x i)) * f x := by
  rw [allBits,diag_run,← List.prod_ofFn, List.ofFn_eq_map]

end Op
end PcpForPpad.Outer.Program
