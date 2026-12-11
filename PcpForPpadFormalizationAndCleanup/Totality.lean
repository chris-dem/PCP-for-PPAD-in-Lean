import Mathlib

/-!
# Generalized circuits and the rounding step of totality

We define generalized-circuit gates with their `ε`-satisfaction semantics
(Table 1 of the paper) and the continuous map `F` whose Brouwer fixed points give
good assignments. We then verify the rounding step of the totality lemma: if `x⋆`
is a fixed point of `F` at a gate (its output equals `F`'s value there) and `x̃` is
obtained by moving every coordinate by at most `ε/40` while keeping the values
`0` and `1` exactly, then `x̃` `ε`-satisfies the gate.

Brouwer's fixed point theorem itself is not formalized here; it is the only
missing ingredient of totality.
-/

namespace PcpForPpad

/-- A gate of a generalized circuit on node set `V`. The last argument is the
output node.

Paper: `def:gcircuit`. -/
inductive Gate (V : Type*) where
  | const (α : ℝ) (z : V)
  | scale (α : ℝ) (a z : V)
  | copy (a z : V)
  | add (a b z : V)
  | sub (a b z : V)
  | less (a b z : V)
  | or (a b z : V)
  | and (a b z : V)
  | not (a z : V)

namespace Gate

variable {V : Type*}

/-- The output node. -/
def out : Gate V → V
  | const _ z | scale _ _ z | copy _ z | add _ _ z | sub _ _ z
  | less _ _ z | or _ _ z | and _ _ z | not _ z => z

/-- `ε`-satisfaction (Table 1). Comparison thresholds are strict, Boolean ones weak.

Paper: `tab:gates`. -/
def Sat (ε : ℝ) (x : V → ℝ) : Gate V → Prop
  | const α z => |x z - α| ≤ ε
  | scale α a z => |x z - α * x a| ≤ ε
  | copy a z => |x z - x a| ≤ ε
  | add a b z => |x z - min (x a + x b) 1| ≤ ε
  | sub a b z => |x z - max (x a - x b) 0| ≤ ε
  | less a b z => (x a < x b - ε → 1 - ε ≤ x z) ∧ (x b + ε < x a → x z ≤ ε)
  | or a b z => ((1 - ε ≤ x a ∨ 1 - ε ≤ x b) → 1 - ε ≤ x z) ∧
      ((x a ≤ ε ∧ x b ≤ ε) → x z ≤ ε)
  | and a b z => ((1 - ε ≤ x a ∧ 1 - ε ≤ x b) → 1 - ε ≤ x z) ∧
      ((x a ≤ ε ∨ x b ≤ ε) → x z ≤ ε)
  | not a z => (x a ≤ ε → 1 - ε ≤ x z) ∧ (1 - ε ≤ x a → x z ≤ ε)

/-- The clipped ramp used for `Less`: `0` below `-ε/2`, `1` above `ε/2`.

Paper: `lem:totality`. -/
noncomputable def ramp (ε t : ℝ): ℝ := min 1 (max 0 (t / ε + 1 / 2))


/-- The step used for Boolean gates: `0` on `[0, 2ε]`, `1` on `[1-2ε, 1]`.

Paper: `lem:totality`. -/
noncomputable def hstep (ε t : ℝ) : ℝ := min 1 (max 0 ((t - 2 * ε) / (1 - 4 * ε)))

/-- The value of the continuous map `F` at the output node of a gate.

Paper: `lem:totality`. -/
noncomputable def eval (ε : ℝ) (x : V → ℝ) : Gate V → ℝ
  | const α _ => α
  | scale α a _ => α * x a
  | copy a _ => x a
  | add a b _ => min (x a + x b) 1
  | sub a b _ => max (x a - x b) 0
  | less a b _ => ramp ε (x b - x a)
  | or a b _ => max (hstep ε (x a)) (hstep ε (x b))
  | and a b _ => min (hstep ε (x a)) (hstep ε (x b))
  | not a _ => 1 - hstep ε (x a)

lemma ramp_one {ε t : ℝ} (hε : 0 < ε) (ht : ε / 2 ≤ t) : ramp ε t = 1 := by
  unfold ramp
  have : 1 / 2 ≤ t / ε := by rw [le_div_iff₀ hε]; linarith
  apply min_eq_left
  exact le_max_of_le_right (by linarith)

lemma ramp_zero {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ -(ε / 2)) : ramp ε t = 0 := by
  unfold ramp
  have : t / ε ≤ -(1 / 2) := by rw [div_le_iff₀ hε]; linarith
  rw [max_eq_left (by linarith)]
  simp

lemma hstep_zero {ε t : ℝ} (hε : ε < 1 / 4) (ht : t ≤ 2 * ε) : hstep ε t = 0 := by
  unfold hstep
  have h : (t - 2 * ε) / (1 - 4 * ε) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_left h]; simp

lemma hstep_one {ε t : ℝ} (hε : ε < 1 / 4) (ht : 1 - 2 * ε ≤ t) : hstep ε t = 1 := by
  unfold hstep
  have h : 1 ≤ (t - 2 * ε) / (1 - 4 * ε) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  apply min_eq_left
  exact le_max_of_le_right h

/-- **Rounding step of totality.** Let `0 < ε < 1/10`, let `x⋆` satisfy the
fixed-point equation at gate `g`, and let `x̃` be
within `ε/40` of `x⋆` everywhere and agree with `x⋆` wherever `x⋆` is `0` or `1`
(as rounding to a mesh containing `0` and `1` does). If the gate parameter lies in
`[0,1]`, then `x̃` `ε`-satisfies `g`.

Paper: `lem:totality`. -/
theorem sat_of_round (g : Gate V) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 10)
    (xs xt : V → ℝ) (hfix : xs g.out = g.eval ε xs)
    (hclose : ∀ v, |xt v - xs v| ≤ ε / 40)
    (hkeep0 : ∀ v, xs v = 0 → xt v = 0) (hkeep1 : ∀ v, xs v = 1 → xt v = 1)
    (hparam : ∀ α a z, g = scale α a z → 0 ≤ α ∧ α ≤ 1) :
    g.Sat ε xt := by
  have hε4 : ε < 1 / 4 := by linarith
  -- unpack closeness into two-sided bounds
  have hc : ∀ v, xs v - ε / 40 ≤ xt v ∧ xt v ≤ xs v + ε / 40 := by
    intro v; have := abs_le.1 (hclose v); constructor <;> linarith [this.1, this.2]
  cases g with
  | const α z =>
    simp only [out, eval] at hfix
    simp only [Sat]
    rw [← hfix]; linarith [hclose z]
  | scale α a z =>
    simp only [out, eval] at hfix
    obtain ⟨h0, h1⟩ := hparam α a z rfl
    simp only [Sat]
    have e1 := hc z; have e2 := hc a
    rw [abs_le]; constructor <;> nlinarith
  | copy a z =>
    simp only [out, eval] at hfix
    simp only [Sat]
    have e1 := hc z; have e2 := hc a
    rw [abs_le]; constructor <;> linarith
  | add a b z =>
    simp only [out, eval] at hfix
    simp only [Sat]
    have e1 := hc z; have e2 := hc a; have e3 := hc b
    rw [abs_le]
    constructor <;>
    rcases le_total (xs a + xs b) 1 with h | h <;>
    rcases le_total (xt a + xt b) 1 with h' | h' <;>
    simp only [min_eq_left, min_eq_right, h, h'] at hfix ⊢ <;> linarith
  | sub a b z =>
    simp only [out, eval] at hfix
    simp only [Sat]
    have e1 := hc z; have e2 := hc a; have e3 := hc b
    rw [abs_le]
    constructor <;>
    rcases le_total (xs a - xs b) 0 with h | h <;>
    rcases le_total (xt a - xt b) 0 with h' | h' <;>
    simp only [max_eq_left, max_eq_right, h, h'] at hfix ⊢ <;> linarith
  | less a b z =>
    simp only [out, eval] at hfix
    simp only [Sat]
    have e2 := hc a; have e3 := hc b
    constructor
    · intro h
      have : ramp ε (xs b - xs a) = 1 := ramp_one hε (by linarith)
      rw [hkeep1 z (hfix.trans this)]; linarith
    · intro h
      have : ramp ε (xs b - xs a) = 0 := ramp_zero hε (by linarith)
      rw [hkeep0 z (hfix.trans this)]; linarith
  | or a b z =>
    simp only [out, eval] at hfix
    simp only [Sat]
    have e2 := hc a; have e3 := hc b
    have hle : ∀ t, hstep ε t ≤ 1 := fun t => min_le_left _ _
    constructor
    · intro h
      have : max (hstep ε (xs a)) (hstep ε (xs b)) = 1 := by
        rcases h with h | h
        · rw [hstep_one hε4 (by linarith)]; exact max_eq_left (hle _)
        · rw [hstep_one hε4 (t := xs b) (by linarith)]; exact max_eq_right (hle _)
      rw [hkeep1 z (hfix.trans this)]; linarith
    · rintro ⟨ha, hb⟩
      have : max (hstep ε (xs a)) (hstep ε (xs b)) = 0 := by
        rw [hstep_zero hε4 (by linarith), hstep_zero hε4 (t := xs b) (by linarith)]; simp
      rw [hkeep0 z (hfix.trans this)]; linarith
  | and a b z =>
    simp only [out, eval] at hfix
    simp only [Sat]
    have e2 := hc a; have e3 := hc b
    have hge : ∀ t, 0 ≤ hstep ε t := fun t => le_min zero_le_one (le_max_left _ _)
    constructor
    · rintro ⟨ha, hb⟩
      have : min (hstep ε (xs a)) (hstep ε (xs b)) = 1 := by
        rw [hstep_one hε4 (by linarith), hstep_one hε4 (t := xs b) (by linarith)]; simp
      rw [hkeep1 z (hfix.trans this)]; linarith
    · intro h
      have : min (hstep ε (xs a)) (hstep ε (xs b)) = 0 := by
        rcases h with h | h
        · rw [hstep_zero hε4 (by linarith)]; exact min_eq_left (hge _)
        · rw [hstep_zero hε4 (t := xs b) (by linarith)]; exact min_eq_right (hge _)
      rw [hkeep0 z (hfix.trans this)]; linarith
  | not a z =>
    simp only [out, eval] at hfix
    simp only [Sat]
    have e2 := hc a
    constructor
    · intro h
      have : 1 - hstep ε (xs a) = 1 := by rw [hstep_zero hε4 (by linarith)]; simp
      rw [hkeep1 z (hfix.trans this)]; linarith
    · intro h
      have : 1 - hstep ε (xs a) = 0 := by rw [hstep_one hε4 (by linarith)]; simp
      rw [hkeep0 z (hfix.trans this)]; linarith

end Gate

/-- Rounding to the nearest multiple of `1/q`.

Paper: `lem:totality`. -/
noncomputable def roundMesh (q : ℕ) (t : ℝ) : ℝ := (⌊q * t + 1 / 2⌋ : ℝ) / q

lemma abs_roundMesh_sub_le {q : ℕ} (hq : 0 < q) (t : ℝ) :
    |roundMesh q t - t| ≤ 1 / (2 * q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold roundMesh
  have h1 := Int.floor_le (q * t + 1 / 2)
  have h2 := Int.lt_floor_add_one (q * t + 1 / 2)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hq']
    have : (-(1 / (2 * q)) + t) * q = q * t - 1 / 2 := by field_simp; ring
    rw [this]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hq']
    have : (1 / (2 * q) + t) * q = q * t + 1 / 2 := by field_simp; ring
    rw [this]; linarith

lemma roundMesh_zero (q : ℕ) : roundMesh q 0 = 0 := by
  simp [roundMesh]; left; norm_num

lemma roundMesh_one {q : ℕ} (hq : 0 < q) : roundMesh q 1 = 1 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold roundMesh
  have : ⌊(q : ℝ) * 1 + 1 / 2⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [this]; push_cast; field_simp

/-- With `q = ⌈20/ε⌉`, rounding moves each value by at most `ε/40`.

Paper: `lem:totality`. -/
lemma roundMesh_close {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |roundMesh ⌈20 / ε⌉₊ t - t| ≤ ε / 40 := by
  have hq : 0 < ⌈20 / ε⌉₊ := Nat.ceil_pos.2 (by positivity)
  refine (abs_roundMesh_sub_le hq t).trans ?_
  have hle : 20 / ε ≤ (⌈20 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < 20 / ε := by positivity
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : 20 ≤ ε * (⌈20 / ε⌉₊ : ℝ) := by
    rw [div_le_iff₀ hε] at hle; linarith
  nlinarith

/-- **Totality, rounding form.** For `0 < ε < 1/10`, if `x⋆ : V → [0,1]` is a fixed
point of `F` (at every gate, the output equals `F`'s value), then rounding every
coordinate to the mesh `(1/q)ℤ`, `q = ⌈20/ε⌉`, `ε`-satisfies every gate whose
parameters lie in `[0,1]`.

Paper: `lem:totality`. -/
theorem totality_of_fixed_point {V : Type*} (gates : Set (Gate V)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1 / 10) (xs : V → ℝ)
    (hfix : ∀ g ∈ gates, xs g.out = g.eval ε xs)
    (hparam : ∀ g ∈ gates, ∀ α a z, g = Gate.scale α a z → 0 ≤ α ∧ α ≤ 1) :
    ∀ g ∈ gates, g.Sat ε (fun v => roundMesh ⌈20 / ε⌉₊ (xs v)) := by
  have hq : 0 < ⌈20 / ε⌉₊ := Nat.ceil_pos.2 (by positivity)
  intro g hg
  refine Gate.sat_of_round g hε hε1 xs _ (hfix g hg) (fun v => roundMesh_close hε _)
    ?_ ?_ (hparam g hg)
  · intro v hv; simp [hv, roundMesh_zero]
  · intro v hv; simp only [hv]; exact roundMesh_one hq

end PcpForPpad
