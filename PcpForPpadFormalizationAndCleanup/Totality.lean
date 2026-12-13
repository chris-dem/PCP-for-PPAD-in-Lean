import PcpForPpadFormalizationAndCleanup.Problems

/-!
# Totality: every generalized circuit has a good assignment

Lemma 11.1 of the paper (part (i) of the main theorem). The proof defines a
continuous map `F` on `[0,1]^V` whose fixed points satisfy every gate after
rounding to the mesh `(1/q)ℤ`, `q = ⌈20/ε⌉`.

* `Gate.sat_of_round`, `totality_of_fixed_point`: the rounding step.
* `GCircuit.totalityMap`: the map `F`; it is continuous and maps the cube to itself.
* `totality_of_brouwer`: the lemma itself, including the size bound `C (M + 1)` in
  both assignment formats, assuming Brouwer's fixed point theorem for cubes
  (`BrouwerCube`), which is not in Mathlib.
* `exists_acceptable`: the same in the form of part (i) of the main theorem.
-/

namespace PcpForPpad

namespace Gate

variable {V : Type*}

/-- The clipped ramp used for `Less`: `0` below `-ε/2`, `1` above `ε/2`.

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
noncomputable def ramp (ε t : ℝ): ℝ := min 1 (max 0 (t / ε + 1 / 2))


/-- The step used for Boolean gates: `0` on `[0, 2ε]`, `1` on `[1-2ε, 1]`.

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
noncomputable def hstep (ε t : ℝ) : ℝ := min 1 (max 0 ((t - 2 * ε) / (1 - 4 * ε)))

/-- The value of the continuous map `F` at the output node of a gate.

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
noncomputable def eval (ε : ℝ) (x : V → ℝ) : Gate ℝ V → ℝ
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

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
theorem sat_of_round (g : Gate ℝ V) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 10)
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

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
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

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
theorem roundMesh_close {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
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

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
theorem totality_of_fixed_point {V : Type*} (gates : Set (Gate ℝ V)) {ε : ℝ}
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


/-! ## The continuous map `F` and the lemma -/

namespace Gate

variable {V : Type*}

lemma ramp_mem_Icc (ε t : ℝ) : ramp ε t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma hstep_mem_Icc (ε t : ℝ) : hstep ε t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Each output of `F` is a continuous function of the assignment.

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
theorem continuous_eval (ε : ℝ) (g : Gate ℝ V) : Continuous fun x : V → ℝ => g.eval ε x := by
  have hr : Continuous (ramp ε) :=
    continuous_const.min (continuous_const.max ((continuous_id.div_const ε).add continuous_const))
  have hh : Continuous (hstep ε) :=
    continuous_const.min (continuous_const.max
      ((continuous_id.sub continuous_const).div_const _))
  cases g with
  | const α z => exact continuous_const
  | scale α a z => exact continuous_const.mul (continuous_apply a)
  | copy a z => exact continuous_apply a
  | add a b z => exact ((continuous_apply a).add (continuous_apply b)).min continuous_const
  | sub a b z => exact ((continuous_apply a).sub (continuous_apply b)).max continuous_const
  | less a b z => exact hr.comp ((continuous_apply b).sub (continuous_apply a))
  | or a b z => exact (hh.comp (continuous_apply a)).max (hh.comp (continuous_apply b))
  | and a b z => exact (hh.comp (continuous_apply a)).min (hh.comp (continuous_apply b))
  | not a z => exact continuous_const.sub (hh.comp (continuous_apply a))

/-- `F` maps the cube `[0,1]^V` into itself when the parameters lie in `[0,1]`.

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
theorem eval_mem_Icc (ε : ℝ) (g : Gate ℝ V) (hp : ∀ α ∈ g.params, 0 ≤ α ∧ α ≤ 1)
    {x : V → ℝ} (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) : g.eval ε x ∈ Set.Icc (0 : ℝ) 1 := by
  cases g with
  | const α z => exact hp α (by simp [params])
  | scale α a z =>
    obtain ⟨h0, h1⟩ := hp α (by simp [params])
    obtain ⟨x0, x1⟩ := hx a
    exact ⟨mul_nonneg h0 x0, by simp only [eval]; nlinarith⟩
  | copy a z => exact hx a
  | add a b z =>
    exact ⟨le_min (add_nonneg (hx a).1 (hx b).1) zero_le_one, min_le_right _ _⟩
  | sub a b z =>
    exact ⟨le_max_right _ _, max_le (by linarith [(hx a).2, (hx b).1]) zero_le_one⟩
  | less a b z => exact ramp_mem_Icc _ _
  | or a b z =>
    exact ⟨le_max_of_le_left (hstep_mem_Icc _ _).1,
      max_le (hstep_mem_Icc _ _).2 (hstep_mem_Icc _ _).2⟩
  | and a b z =>
    exact ⟨le_min (hstep_mem_Icc _ _).1 (hstep_mem_Icc _ _).1,
      min_le_of_left_le (hstep_mem_Icc _ _).2⟩
  | not a z =>
    simp only [eval]
    exact ⟨sub_nonneg.2 (hstep_mem_Icc _ _).2, by linarith [(hstep_mem_Icc ε (x a)).1]⟩

end Gate

/-- The unit cube `[0,1]^ι`.

Auxiliary. -/
abbrev unitCube (ι : Type*) : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1

/-- **Brouwer's fixed point theorem for cubes**: every continuous self-map of
`[0,1]ⁿ` has a fixed point. It is not in Mathlib, so totality takes it as a
hypothesis.

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
def BrouwerCube : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)), Continuous f →
    Set.MapsTo f (unitCube (Fin n)) (unitCube (Fin n)) → ∃ x ∈ unitCube (Fin n), f x = x

/-- The mesh denominator `q = ⌈20/ε⌉`.

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
noncomputable def meshDen (ε : ℚ) : ℕ := ⌈20 / (ε : ℝ)⌉₊

namespace GCircuit

variable (G : GCircuit)

/-- The map `F` of the proof of Lemma 11.1: at the output node of each gate the
value of the gate's continuous version, and `0` at nodes that are no gate's output.

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
noncomputable def totalityMap (ε : ℝ) (x : Fin G.numNodes → ℝ) : Fin G.numNodes → ℝ :=
  fun z => match G.gates.find? (fun g => decide (g.out = z)) with
    | some g => g.toReal.eval ε x
    | none => 0

/-- `F` is continuous.

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
theorem continuous_totalityMap (ε : ℝ) : Continuous (G.totalityMap ε) := by
  refine continuous_pi fun z => ?_
  cases h : G.gates.find? (fun g => decide (g.out = z)) with
  | none => simp only [totalityMap, h]; exact continuous_const
  | some g => simp only [totalityMap, h]; exact Gate.continuous_eval ε _

/-- `F` maps the cube `[0,1]^V` into itself.

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
theorem mapsTo_totalityMap (ε : ℝ) :
    Set.MapsTo (G.totalityMap ε) (unitCube _) (unitCube _) := by
  intro x hx z _
  cases h : G.gates.find? (fun g => decide (g.out = z)) with
  | none => simp only [totalityMap, h]; exact ⟨le_rfl, zero_le_one⟩
  | some g =>
    simp only [totalityMap, h]
    have hg := List.mem_of_find?_eq_some h
    refine Gate.eval_mem_Icc ε _ ?_ (fun v => hx v (Set.mem_univ v))
    intro α hα
    rw [Gate.params_map, List.mem_map] at hα
    obtain ⟨β, hβ, rfl⟩ := hα
    obtain ⟨h0, h1⟩ := G.params_mem g hg β hβ
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

lemma find?_out {g : Gate ℚ (Fin G.numNodes)} (hg : g ∈ G.gates) :
    G.gates.find? (fun h => decide (h.out = g.out)) = some g := by
  obtain ⟨g', hg'⟩ : ∃ g', G.gates.find? (fun h => decide (h.out = g.out)) = some g' :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨g, hg, by simp⟩)
  have hmem := List.mem_of_find?_eq_some hg'
  have hp := List.find?_some hg'
  simp only [decide_eq_true_eq] at hp
  rw [hg', List.inj_on_of_nodup_map G.outputs_nodup hmem hg hp]

/-- At a gate's output node, `F` is the gate's continuous version.

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
theorem totalityMap_out (ε : ℝ) (x : Fin G.numNodes → ℝ) {g : Gate ℚ (Fin G.numNodes)}
    (hg : g ∈ G.gates) : G.totalityMap ε x g.out = g.toReal.eval ε x := by
  simp only [totalityMap, G.find?_out hg]

end GCircuit

lemma roundMesh_eq_nat {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : ℕ, k ≤ q ∧ roundMesh q t = k / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set f := ⌊(q : ℝ) * t + 1 / 2⌋ with hf
  have hf0 : 0 ≤ f := Int.floor_nonneg.2 (by nlinarith [ht.1])
  have hfq : f ≤ q := by
    have : f < (q : ℤ) + 1 := by
      rw [hf, Int.floor_lt]; push_cast; nlinarith [ht.2]
    omega
  refine ⟨f.toNat, by omega, ?_⟩
  unfold roundMesh
  rw [← hf]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hf0).symm

lemma length_bitsLE_le : ∀ fuel n, (bitsLE fuel n).length ≤ fuel
  | 0, _ => by simp [bitsLE]
  | fuel + 1, n => by
    unfold bitsLE
    split_ifs
    · simp
    · simpa using length_bitsLE_le fuel (n / 2)

lemma length_binDigits_le (n : ℕ) : (binDigits n).length ≤ n + 1 := by
  unfold binDigits
  split_ifs
  · simp
  · simpa using (length_bitsLE_le n n).trans (Nat.le_succ n)

lemma length_selfDelim_le (n : ℕ) : (selfDelim n).length ≤ 2 * n + 4 := by
  have h : (selfDelim n).length = 2 * (binDigits n).length + 2 := by
    simp only [selfDelim, List.length_append, List.length_flatMap, List.length_cons,
      List.length_nil]
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  have := length_binDigits_le n
  omega

lemma length_flatMap_le {α β : Type*} {f : α → List β} {c : ℕ} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).length ≤ c) → (l.flatMap f).length ≤ l.length * c
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := length_flatMap_le (l := l) fun b hb => h b (by simp [hb])
    nlinarith

lemma length_encodeRat_le {q : ℕ} (hq : 0 < q) {k : ℕ} (hk : k ≤ q) :
    (encodeRat ((k : ℚ) / q)).length ≤ 4 * q + 8 := by
  set x : ℚ := (k : ℚ) / q with hx
  have hden : x.den ≤ q := by
    have h1 : (x.den : ℤ) ∣ (q : ℤ) := by
      rw [hx, Rat.natCast_div_eq_divInt]; exact Rat.den_dvd _ _
    exact Nat.le_of_dvd hq (by exact_mod_cast h1)
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by exact_mod_cast hq)]; exact_mod_cast hk
  have hnum : x.num ≤ x.den := by
    have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
    have : (x.num : ℚ) / x.den ≤ 1 := by rwa [Rat.num_div_den]
    rw [div_le_one hd] at this
    exact_mod_cast this
  have h1 := length_selfDelim_le x.num.toNat
  have h2 := length_selfDelim_le x.den
  have h3 : x.num.toNat ≤ q := by omega
  simp only [encodeRat, List.length_append]
  omega

/-- **Lemma 11.1 (totality).** Assume Brouwer's theorem for cubes. For every
rational `0 < ε < 1/10`, every generalized circuit has an assignment on the mesh
`(1/q)ℤ`, `q = ⌈20/ε⌉`, that `ε`-satisfies *all* its gates, and it has at most
`C (M + 1)` bits with `C = 4q + 8`, both in the common-denominator format and with
each value written as its own fraction.

Paper: `lem:totality`.

[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
theorem totality_of_brouwer (hB : BrouwerCube) {ε : ℚ} (hε : 0 < ε) (hε1 : ε < 1 / 10)
    (G : GCircuit) :
    ∃ k : Fin G.numNodes → ℕ, (∀ v, k v ≤ meshDen ε) ∧
      (∀ g ∈ G.gates, g.toReal.Sat ε (fun v => (((k v : ℚ) / meshDen ε : ℚ) : ℝ))) ∧
      (encodeMesh (meshDen ε) (List.ofFn k)).length ≤ (4 * meshDen ε + 8) * (G.M + 1) ∧
      (encodeAssignment (List.ofFn fun v => (k v : ℚ) / meshDen ε)).length ≤
        (4 * meshDen ε + 8) * (G.M + 1) := by
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε1r : (ε : ℝ) < 1 / 10 := by
    have := (Rat.cast_lt (K := ℝ)).2 hε1; push_cast at this; linarith
  have hq : 0 < meshDen ε := Nat.ceil_pos.2 (by positivity)
  obtain ⟨xs, hxs, hfix⟩ := hB _ _ (G.continuous_totalityMap ε) (G.mapsTo_totalityMap ε)
  have hxs' : ∀ v, xs v ∈ Set.Icc (0 : ℝ) 1 := fun v => hxs v (Set.mem_univ v)
  choose k hkq hk using fun v => roundMesh_eq_nat hq (hxs' v)
  refine ⟨k, hkq, ?_, ?_, ?_⟩
  · intro g hg
    have hround : (fun v => (((k v : ℚ) / meshDen ε : ℚ) : ℝ)) =
        fun v => roundMesh (meshDen ε) (xs v) := by
      funext v; rw [hk v]; push_cast; rfl
    rw [hround]
    refine Gate.sat_of_round _ hεr hε1r xs _ ?_ (fun v => roundMesh_close hεr _) ?_ ?_ ?_
    · rw [Gate.out_map, ← G.totalityMap_out (ε : ℝ) xs hg, hfix]
    · intro v hv; simp [hv, roundMesh_zero]
    · intro v hv; simp only [hv]; exact roundMesh_one hq
    · intro α a z h
      have hmem : (α : ℝ) ∈ g.toReal.params := by rw [h]; simp [Gate.params]
      rw [Gate.toReal, Gate.params_map, List.mem_map] at hmem
      obtain ⟨β, hβ, rfl⟩ := hmem
      obtain ⟨h0, h1⟩ := G.params_mem g hg β hβ
      exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  · have hn := G.numNodes_lt_M
    have h1 : ((List.ofFn k).flatMap selfDelim).length ≤ G.numNodes * (2 * meshDen ε + 4) := by
      have := length_flatMap_le (f := selfDelim) (c := 2 * meshDen ε + 4) (l := List.ofFn k)
        (fun a ha => by
          obtain ⟨v, rfl⟩ := List.mem_ofFn.1 ha
          exact (length_selfDelim_le _).trans (by have := hkq v; omega))
      simpa using this
    have h2 := length_selfDelim_le (meshDen ε)
    simp only [encodeMesh, List.length_append]
    calc (selfDelim (meshDen ε)).length + ((List.ofFn k).flatMap selfDelim).length
        ≤ (2 * meshDen ε + 4) + G.numNodes * (2 * meshDen ε + 4) := by omega
      _ = (2 * meshDen ε + 4) * (G.numNodes + 1) := by ring
      _ ≤ (4 * meshDen ε + 8) * (G.M + 1) := Nat.mul_le_mul (by omega) (by omega)
  · have hn := G.numNodes_lt_M
    have := length_flatMap_le (f := encodeRat) (c := 4 * meshDen ε + 8)
      (l := List.ofFn fun v => (k v : ℚ) / meshDen ε) (fun a ha => by
        obtain ⟨v, rfl⟩ := List.mem_ofFn.1 ha
        exact length_encodeRat_le hq (hkq v))
    simp only [List.length_ofFn] at this
    simp only [encodeAssignment]
    calc _ ≤ G.numNodes * (4 * meshDen ε + 8) := this
      _ ≤ (4 * meshDen ε + 8) * (G.M + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)

/-- **Part (i) of the main theorem.** Assume Brouwer's theorem for cubes. For every
rational `0 < ε < 1/10` and every `δ ≥ 0` there is a fixed polynomial `p`,
`p(M) = (4q + 8)(M + 1)`, such that every generalized circuit has an acceptable
assignment (Definition 2.3).

Paper: `thm:main`, `lem:totality`.

[Theorem 2.7 (Quasilinear PCP for PPAD), p. 9](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=9)
[Lemma 11.1 (A fixed rational mesh satisfies every gate; rounding step), p. 56](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=56) -/
theorem exists_acceptable (hB : BrouwerCube) {ε : ℚ} (hε : 0 < ε) (hε1 : ε < 1 / 10)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ p : Polynomial ℕ, ∀ G : GCircuit, ∃ x, G.Acceptable ε δ p x := by
  refine ⟨Polynomial.C (4 * meshDen ε + 8) * (Polynomial.X + 1), fun G => ?_⟩
  obtain ⟨k, hkq, hsat, -, hlen⟩ := totality_of_brouwer hB hε hε1 G
  have hq : (0 : ℚ) < meshDen ε := by
    have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
    exact_mod_cast Nat.ceil_pos.2 (by positivity)
  refine ⟨fun v => (k v : ℚ) / meshDen ε, fun v => ⟨by positivity, ?_⟩, ?_, ?_⟩
  · rw [div_le_one hq]; exact_mod_cast hkq v
  · simpa using hlen
  · have : G.failedCount ε (fun v => (((k v : ℚ) / meshDen ε : ℚ) : ℝ)) = 0 := by
      classical
      unfold GCircuit.failedCount
      simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, Bool.not_eq_eq_eq_not,
        Bool.not_true, decide_eq_false_iff_not, not_not]
      exact hsat
    rw [this]; push_cast; exact mul_nonneg hδ (Nat.cast_nonneg _)

end PcpForPpad
