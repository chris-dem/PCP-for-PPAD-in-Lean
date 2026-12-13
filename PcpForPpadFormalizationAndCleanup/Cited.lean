import Mathlib
import PcpForPpadFormalizationAndCleanup.Totality

/-!
# The cited theorems

The proof of the main theorem uses a few published theorems that Mathlib does not
have. Each one is stated here as a `Prop`, in the form the original actually uses it.
Where that form is weaker than the published theorem, the docstring says so. They are
bundled as one structure `CitedTheorems`, the intended sole hypothesis of the main
theorem. Nothing here is assumed globally: a Lean proof uses a cited theorem only if
it takes it as a hypothesis.

| Field | Published source | Use in the original |
|---|---|---|
| `brouwer` | Brouwer (1911) | §6, totality |
| `mgg` | Margulis (1973), Gabber–Galil (1981); Isabelle AFP `mgg_numerical_radius` | §3, §6, §9: label expander, replica gap |
| `goldbach` | Helfgott (2013), or Vinogradov's theorem | §3: the group of quasilinear order |
| `linnik` | Linnik; Xylouris (2011), Thm 1.1 | §3: the outer prime field |
| `bgElementary` | Bourgain–Gamburd (2008), Thm 1 | §3: expansion of `PGL₂(𝔽_p)` |
| `kazhdanEL` | Ershov–Jaikin-Zapirain (2010), Thm 1.1 | §8: expansion of the inner affine group |
| `shalom` | Shalom (1999), Thm 3.4 and Cor 3.5 | §8: the translation sector |
| `friedlSudan` | Friedl–Sudan (1995), corrected Thm 13 | §8: low-degree replacement |

`brouwer` and `mgg` are to be proved in Lean later; the others are major
formalization projects of their own.
-/

namespace PcpForPpad

open Matrix MatrixGroups

/-! ## Margulis–Gabber–Galil -/

/-- The eight labelled moves of the Margulis–Gabber–Galil multigraph on `ℤ_s²`:
`(x ± 2y, y)`, `(x ± (2y+1), y)`, `(x, y ± 2x)`, `(x, y ± (2x+1))`.

Paper: `def:cited`.

[Definition 14.1 (Cited theorems), p. 68](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=68) -/
def mggMove (s : ℕ) : Fin 8 → ZMod s × ZMod s → ZMod s × ZMod s :=
  ![fun z => (z.1 + 2 * z.2, z.2), fun z => (z.1 - 2 * z.2, z.2),
    fun z => (z.1 + (2 * z.2 + 1), z.2), fun z => (z.1 - (2 * z.2 + 1), z.2),
    fun z => (z.1, z.2 + 2 * z.1), fun z => (z.1, z.2 - 2 * z.1),
    fun z => (z.1, z.2 + (2 * z.1 + 1)), fun z => (z.1, z.2 - (2 * z.1 + 1))]

/-- **Margulis–Gabber–Galil.** For every modulus `s ≥ 1`, the normalized eight-move
operator `(Tf)(z) = (1/8) ∑ᵢ f(moveᵢ z)` has numerical radius at most `5√2/8` on
mean-zero functions. The moves come in inverse pairs, so `T` is self-adjoint and this
is also its norm there. This is the statement of the Isabelle AFP lemma
`mgg_numerical_radius`, which the original cites.

Paper: `def:cited`.

[Definition 14.1 (Cited theorems), p. 68](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=68) -/
def MGGNumericalRadius : Prop :=
  ∀ (s : ℕ) [NeZero s] (f : ZMod s × ZMod s → ℝ), ∑ z, f z = 0 →
    |∑ z, f z * ((∑ i, f (mggMove s i z)) / 8)| ≤ 5 * Real.sqrt 2 / 8 * ∑ z, f z ^ 2

/-! ## Number theory -/

/-- **Ternary Goldbach, eventually.** Every sufficiently large odd number is a sum of
three primes. The original quotes Helfgott's theorem (every odd `n > 5`), but applies
it only to `r - 3` for `r ≥ ℓ + C` with `C` a sufficiently large absolute constant,
so this weaker form, which is Vinogradov's theorem, is enough.

Paper: `def:cited`.

[Definition 14.1 (Cited theorems), p. 68](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=68) -/
def TernaryGoldbachEventually : Prop :=
  ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Odd n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

/-- **Linnik's theorem, for powers of two.** There are absolute constants `C, L` such
that for every `m = 2ʳ` there is a prime `p ≡ 1 (mod m)` with `m < p ≤ C mᴸ`. The
original quotes Xylouris's effective form of Linnik's theorem for all moduli, but uses
it only for `m = M_o = 2ʳ`.

Paper: `def:cited`.

[Definition 14.1 (Cited theorems), p. 68](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=68) -/
def LinnikPowTwo : Prop :=
  ∃ C L : ℕ, ∀ r : ℕ, ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD 2 ^ r] ∧ 2 ^ r < p ∧ p ≤ C * (2 ^ r) ^ L

/-! ## Expansion in `SL₂(𝔽_p)` -/

/-- The upper unit elementary matrix `[[1,1],[0,1]]` in `SL₂`.

Auxiliary. -/
def slUpper (R : Type*) [CommRing R] : SL(2, R) := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

/-- The lower unit elementary matrix `[[1,0],[1,1]]` in `SL₂`.

Auxiliary. -/
def slLower (R : Type*) [CommRing R] : SL(2, R) := ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩

/-- **Bourgain–Gamburd, elementary generators.** The Cayley graphs of `SL₂(𝔽_p)` with
respect to the upper and lower unit elementary matrices and their inverses have a
uniform upper spectral gap: for some `c > 0`, every prime `p` and every mean-zero
`f`, `⟨f, Tf⟩ ≤ (1 - c) ‖f‖²`, where `T` averages over the four right moves. This is
the elementary-generator case of Bourgain–Gamburd's Theorem 1 (equivalently, of
Selberg's theorem), as the original uses it.

Paper: `def:cited`.

[Definition 14.1 (Cited theorems), p. 68](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=68) -/
def BGElementaryGap : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (f : SL(2, ZMod p) → ℝ), ∑ g, f g = 0 →
    ∑ g, f g * ((f (g * slUpper _) + f (g * (slUpper _)⁻¹) + f (g * slLower _) +
      f (g * (slLower _)⁻¹)) / 4) ≤ (1 - c) * ∑ g, f g ^ 2

/-! ## Property (T) and Shalom's displacement bound

Both are used in the original only through finite quotients of `𝔽₂[t]`: the field
`K = 𝔽₂[t]/(q(t))` with `α` the image of `t`, so that `1` and `α` generate `K` as a
ring. They are stated here for finite-dimensional orthogonal representations of the
finite groups, which is what the original pulls back. Both statements follow from the
published ones by pulling back along `𝔽₂[t] → K`, `t ↦ α`.
-/

/-- The elementary matrix `e_ij(c) = 1 + c E_ij` (`i ≠ j`) in `SL_r`.

Auxiliary. -/
def elemSL {r : ℕ} {R : Type*} [CommRing R] (i j : Fin r) (h : i ≠ j) (c : R) : SL(r, R) :=
  ⟨transvection i j c, det_transvection_of_ne i j h c⟩

/-- **Property (T) for `EL_r`, `r ≥ 3` (Ershov–Jaikin-Zapirain).** For each `r ≥ 3`
there is `κ > 0` such that for every finite field `K` of characteristic two generated
as a ring by one element `α`, every finite-dimensional orthogonal representation of
`SL_r(K)` without nonzero invariant vectors moves every vector `v` by at least `κ‖v‖`
under some `e_ij(1)` or `e_ij(α)`. The original quotes the explicit constant
`κ_r = [8(48√2 + 2√(3r))]⁻¹` for `SL_r(𝔽₂[t])` and uses only its positivity and its
independence of the field.

Paper: `def:cited`.

[Definition 14.1 (Cited theorems), p. 68](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=68) -/
def KazhdanEL : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ κ : ℝ, 0 < κ ∧
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (α : K), Subring.closure ({α} : Set K) = ⊤ →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (σ : SL(r, K) →* (V ≃ₗᵢ[ℝ] V)),
      (∀ v : V, (∀ g, σ g v = v) → v = 0) →
      ∀ v : V, ∃ (i j : Fin r) (h : i ≠ j) (c : K), (c = 1 ∨ c = α) ∧
        κ * ‖v‖ ≤ ‖σ (elemSL i j h c) v - v‖

/-- **Shalom's displacement bound.** For a finite field `K` of characteristic two
generated as a ring by `α`, and every finite-dimensional orthogonal representation of
`K² ⋊ SL₂(K)` (given by the translations `τ` and the linear part `σ`, with
`σ(g) τ(a) σ(g)⁻¹ = τ(g a)`), every translation moves every vector by at most `484`
times the displacement under one of the basis translations or `e₁₂(1), e₁₂(α), e₂₁(1),
e₂₁(α)`. This is the homogeneous form of Shalom's Corollary 3.5 for `𝔽₂[t]` that the
original uses.

Paper: `def:cited`.

[Definition 14.1 (Cited theorems), p. 68](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=68) -/
def ShalomDisplacement : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (α : K), Subring.closure ({α} : Set K) = ⊤ →
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (τ : Multiplicative (Fin 2 → K) →* (V ≃ₗᵢ[ℝ] V)) (σ : SL(2, K) →* (V ≃ₗᵢ[ℝ] V)),
    (∀ g a, σ g * τ (.ofAdd a) * (σ g)⁻¹ = τ (.ofAdd ((g : Matrix (Fin 2) (Fin 2) K) *ᵥ a))) →
    ∀ (v : V) (a : Fin 2 → K), ∃ w ∈ ({τ (.ofAdd (Pi.single 0 1)), τ (.ofAdd (Pi.single 1 1)),
        σ (elemSL 0 1 (by decide) 1), σ (elemSL 0 1 (by decide) α),
        σ (elemSL 1 0 (by decide) 1), σ (elemSL 1 0 (by decide) α)} : Set (V ≃ₗᵢ[ℝ] V)),
      ‖τ (.ofAdd a) v - v‖ ≤ 484 * ‖w v - v‖

/-! ## The low-degree test -/

/-- The fraction of triples `(x, h, t) ∈ 𝔽ᵐ × 𝔽ᵐ × 𝔽` at which the line claim
`claim x h` disagrees with `f` at the point `x + t h`. The direction `h = 0` is
allowed.

Auxiliary. -/
noncomputable def lineDisagreement {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (f : (Fin m → F) → F) (claim : (Fin m → F) → (Fin m → F) → Polynomial F) : ℝ :=
  ((Finset.univ.filter fun xht : (Fin m → F) × (Fin m → F) × F =>
      (claim xht.1 xht.2.1).eval xht.2.2 ≠ f (xht.1 + xht.2.2 • xht.2.1)).card : ℝ) /
    Fintype.card ((Fin m → F) × (Fin m → F) × F)

/-- The fraction of points at which `f` differs from the polynomial `p`.

Auxiliary. -/
noncomputable def polyDistance {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (f : (Fin m → F) → F) (p : MvPolynomial (Fin m) F) : ℝ :=
  ((Finset.univ.filter fun x => f x ≠ MvPolynomial.eval x p).card : ℝ) /
    Fintype.card (Fin m → F)

/-- **The low-degree test (Friedl–Sudan, corrected Theorem 13).** For every `η > 0`
there is `C_η` such that if `|𝔽| ≥ C_η D`, `D ≥ 1`, and univariate claims of degree at
most `D` disagree with `f : 𝔽ᵐ → 𝔽` on a fraction `e ≤ 1/8 - η` of (point, direction,
parameter) triples, then some polynomial of total degree at most `D` is within
distance `2e` of `f`. The constant does not depend on `m`. The original uses
`η = 1/16`.

Paper: `def:cited`.

[Definition 14.1 (Cited theorems), p. 68](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=68) -/
def FriedlSudanLowDegree : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (m D : ℕ),
    1 ≤ D → C * D ≤ Fintype.card F →
    ∀ (f : (Fin m → F) → F) (claim : (Fin m → F) → (Fin m → F) → Polynomial F),
      (∀ x h, (claim x h).natDegree ≤ D) → lineDisagreement f claim ≤ 1 / 8 - η →
      ∃ p : MvPolynomial (Fin m) F, p.totalDegree ≤ D ∧
        polyDistance f p ≤ 2 * lineDisagreement f claim

/-! ## All of them -/

/-- The cited theorems the main theorem depends on. The plan is that this list only
shrinks: `brouwer` and `mgg` are to be proved in Lean, and replacing `goldbach` and
`linnik` by Bertrand's postulate and Dirichlet's theorem (both in Mathlib) is to be
studied.

Paper: `def:cited`.

[Definition 14.1 (Cited theorems), p. 68](file:///Users/christosdemetriou/projects/lean-projects/pcp-for-ppad-formalization-and-cleanup/paper/PCP-for-PPAD-readable.pdf#page=68) -/
structure CitedTheorems : Prop where
  brouwer : BrouwerCube
  mgg : MGGNumericalRadius
  goldbach : TernaryGoldbachEventually
  linnik : LinnikPowTwo
  bgElementary : BGElementaryGap
  kazhdanEL : KazhdanEL
  shalom : ShalomDisplacement
  friedlSudan : FriedlSudanLowDegree

end PcpForPpad
