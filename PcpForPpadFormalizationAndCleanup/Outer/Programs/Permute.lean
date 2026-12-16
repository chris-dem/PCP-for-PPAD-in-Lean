import PcpForPpadFormalizationAndCleanup.Outer.Programs.Scalar

namespace PcpForPpad.Outer.Program.Op

variable {K : Type} [Field K] {n : ℕ}

/-- Auxiliary. -/
def mask (i : Fin n) (b : Fin 2) : Op n K := weight i fun t => if t = b then 1 else 0

/-- Auxiliary. -/
def controlled (i j : Fin n) : Op n K := add (mask i 0) (seq (flip j) (mask i 1))

/-- Auxiliary. -/
def xor (i j : Fin n) (x : Address n) : Address n := fun t =>
  if t = j then x t + x i else x t

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem controlled_run (i j : Fin n) (f : ArrayK n K) (x : Address n) :
    (controlled i j).run f x = f (xor i j x) := by
  have hc : x i = 0 ∨ x i = 1 := by omega
  rcases hc with h|h
  · have he : xor i j x = x := by funext t; simp [xor,h]
    simp [he,controlled,mask,run,h]
  · have he : xor i j x = toggle j x := by funext t; simp [xor,h,toggle]
    simp [he,controlled,mask,run,h]

/-- Auxiliary. -/
def exchange (i j : Fin n) : Op n K :=
  if i = j then keep else seq (controlled i j) (seq (controlled j i) (controlled i j))

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem exchange_run (i j : Fin n) (f : ArrayK n K) (x : Address n) :
    (exchange i j).run f x = f (x ∘ Equiv.swap i j) := by
  unfold exchange
  split
  · subst j; simp [run]
  rename_i h
  rw [run,run,controlled_run,controlled_run,controlled_run]
  congr 1
  funext t
  have hx : ∀ a b : Fin 2, a + (b+a) = b ∧ b+a+(a+(b+a)) = a := by decide
  by_cases hi : t = i
  · subst t; simp [xor,h,(hx _ _).1]
  by_cases hj : t = j
  · subst t; simp [xor,h,Ne.symm h,(hx _ _).1]
    omega
  simp [xor,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Auxiliary. -/
def route : List (Fin n) → Equiv.Perm (Fin n) → Op n K
  | [], _ => keep
  | i :: l, p => seq (route l (Equiv.swap i (p i) * p)) (exchange i (p i))

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem route_run (l : List (Fin n)) (p : Equiv.Perm (Fin n)) (h : ∀ j ∉ l, p j = j)
    (f : ArrayK n K) (x : Address n) : (route l p).run f x = f (x ∘ p) := by
  induction l generalizing p x with
  | nil =>
    have he : p = 1 := Equiv.ext fun j => h j (by simp)
    rw [he]; rfl
  | cons i l ih =>
    have hn (j) (hj : j ∉ l) : (Equiv.swap i (p i) * p) j = j := by
      by_cases he : j = i
      · subst j; simp
      have ht := h j (by simp [he,hj])
      have hu : j ≠ p i := fun e => he (p.injective (ht.trans e))
      simp [ht,Equiv.swap_apply_of_ne_of_ne he hu]
    rw [route,run,exchange_run,ih _ hn]
    congr 1
    funext j
    simp

/-- Auxiliary. -/
def permute (p : Equiv.Perm (Fin n)) : Op n K := route (List.finRange n) p

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem permute_run (p : Equiv.Perm (Fin n)) (f : ArrayK n K) (x : Address n) :
    (permute p).run f x = f (x ∘ p) := route_run _ p (by simp) f x

/-- Paper: `lem:scalar-programs`.

[Final Version, Scalar programs, p. 31](../../../paper/PCP-for-PPAD-final.pdf#page=31) -/
theorem permute_size (p : Equiv.Perm (Fin n)) : (permute (K := K) p).size ≤ 12*n := by
  suffices ∀ l : List (Fin n), ∀ q : Equiv.Perm (Fin n), (route (K := K) l q).size ≤ 12*l.length by
    simpa [permute] using this (List.finRange n) p
  intro l
  induction l with
  | nil => intro q; exact le_rfl
  | cons i l ih =>
    intro q
    have := ih (Equiv.swap i (q i) * q)
    rw [route,size,List.length_cons,exchange]
    split <;> simp only [controlled,mask,size] <;> omega

end PcpForPpad.Outer.Program.Op
