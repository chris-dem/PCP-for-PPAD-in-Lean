import PcpForPpadFormalizationAndCleanup.Outer.Codes.Polynomial
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Interface

namespace PcpForPpad.Outer
open Cslib.Algorithms.Lean Walk
noncomputable section
open scoped Classical

/-- Only the circuit and three binary frequencies are input data.
Paper: `lem:outer-construction`.

[Final Version, Public construction and costs, p. 30](../../../paper/PCP-for-PPAD-final.pdf#page=30) -/
structure Request (pad : ℕ) where
  n : ℕ
  circuit : EOLCircuitInstance n
  freq : Fin 3 → Bits (Fin (padded (tapeLog circuit) pad))

/-- Auxiliary. -/
structure Header (r : ℕ) where
  L : IndexGroup r
  q : ℕ
  prime : Fact q.Prime
  large : 2 < q

attribute [instance] Header.prime

variable {r s t k j pad : ℕ} (e : Repetition s t k j) (m A B : ℕ)

/-- Auxiliary. -/
def selectPrimes (r : ℕ) : Option (Header r) := by
  let U := A*(2^r)^B
  match ht : (findBlocks r).ret, hp : (findPrime (2^r) U).ret with
  | some (a,b,c), some q =>
    have he : a.Prime ∧ b.Prime ∧ c.Prime ∧ a+b+c+3 = r :=
      of_decide_eq_true (show (blockTest r (a,b,c)).ret from
        List.find?_some (p := fun x => (blockTest r x).ret) (l := (List.range r) ×ˢ
          ((List.range r) ×ˢ (List.range r))) ht)
    have hq : q.Prime ∧ q % (2^r) = 1 % (2^r) ∧ 2^r < q :=
      of_decide_eq_true (show (primeTest (2^r) U q).ret from
        List.find?_some (p := fun x => (primeTest (2^r) U x).ret) (l := List.range (U+1)) hp)
    have hr : 1 ≤ r := by omega
    have hu : 2 ≤ 2^r := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr
    exact some ⟨⟨a,b,c,⟨he.1⟩,⟨he.2.1⟩,⟨he.2.2.1⟩,he.2.2.2⟩,q,⟨hq.1⟩,hu.trans_lt hq.2.2⟩
  | _,_ => exact none

lemma select_eq (G : IndexGroup r) (q : ℕ) [fq : Fact q.Prime] (hq : 2 < q)
    (ht : (findBlocks r).ret = some (G.a,G.b,G.c))
    (hp : (findPrime (2^r) (A*(2^r)^B)).ret = some q) :
    selectPrimes A B r = some ⟨G,q,fq,hq⟩ := by
  unfold selectPrimes
  dsimp only
  split
  · rename_i a b c p h₁ h₂
    rw [ht] at h₁
    rw [hp] at h₂
    simp only [Option.some.injEq,Prod.mk.injEq] at h₁ h₂
    obtain ⟨rfl,rfl,rfl⟩ := h₁
    subst p
    rfl
  · simp_all
    rename_i contra
    exact contra _ _ _ q rfl rfl rfl rfl

/-- Auxiliary. -/
def Request.width (x : Request pad) := padded (tapeLog x.circuit) pad

/-- Auxiliary. -/
def Request.bits (x : Request pad) (G : IndexGroup x.width) (i : Fin 3) : Bits G.Bit :=
  let v := Listing.bits G
  let h : v.size = x.width := v.size_eq.trans (Nat.card_eq_fintype_card.symm.trans G.sizes.1)
  x.freq i ∘ (v.get.symm.trans (finCongr h))

/-- Auxiliary. -/
abbrev ConstructionResult (s t : ℕ) := Σ r, Σ a : Header r,
  Public (Torus s) (BaseLabel t) (Gamma a.L.perm) (GaloisField a.q 4)

variable [NeZero s]

/-- A single call includes reading the input and both prime searches.
The proof of success rules out the failure branch on every input.
Paper: `lem:outer-construction`.

[Final Version, Public construction and costs, p. 30](../../../paper/PCP-for-PPAD-final.pdf#page=30) -/
def construct (x : Request pad) : TimeM ℕ (Option (ConstructionResult s t)) :=
  let r := x.width
  let scan := 128*(x.circuit.N+1)^2
  match selectPrimes A B r with
  | none => ⟨none,(findBlocks r).time + (findPrime (2^r) (A*(2^r)^B)).time + scan⟩
  | some a =>
    let run := publicRun e m A B a.L a.q a.large (x.bits a.L)
    ⟨some ⟨r,a,run.ret⟩,run.time + scan⟩

/-- The selected primes, root, size and actual checks are certified
together. The statement exposes a single annotated program to Phase 6.
Paper: `lem:outer-construction`, `thm:outer-codes`.

[Final Version, Public construction and costs, p. 30](../../../paper/PCP-for-PPAD-final.pdf#page=30)
[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem construction (hg : TernaryGoldbachEventually) (bg : BGElementaryGap)
    (hl : LinnikPowTwo) (mg : MGGNumericalRadius) :
    ∃ (p : OuterParams) (t s : ℕ) (_ : NeZero s) (k j m : ℕ)
      (e : Repetition s t k j) (pad A B : ℕ),
      Fintype.card (BaseLabel t) = p.d₀ ∧
      p.agreement = agreementConstant p.d₀ (delta p.l₀) ∧
      ((mgg s).half.power t).Contracts p.l₀ ∧
      PolyCost (construct (pad := pad) e m A B) (fun x => x.circuit.N) ∧
      ∀ x : Request pad, ∃ (a : Header x.width),
        ∃ out : Public (Torus s) (BaseLabel t) (Gamma a.L.perm) (GaloisField a.q 4),
        (construct e m A B x).ret = some ⟨x.width,a,out⟩ ∧
        4 * Macro.height x.circuit ≤ 2^x.width ∧
        2^x.width ≤ 12 * 2^(pad+2) * x.circuit.N ∧
        2^x.width < a.q ∧ a.q ≤ A*(2^x.width)^B ∧
        (∃ i, out.root = some i ∧
          IsPrimitiveRoot (algebraMap (ZMod a.q) (GaloisField a.q 4) i) (2^x.width)) ∧
        Public.Valid a.L ((mgg s).half.power t) p.spectral (x.bits a.L) out := by
  obtain ⟨p,t,s,hs,k,j,m,e,pad,A,B,hd,hc,hp,_,family⟩ := outer_family hg bg hl mg
  refine ⟨p,t,s,hs,k,j,m,e,pad,A,B,?_,hc,hp,?_,?_⟩
  · rw [hd]; simp [BaseLabel]
  · let poly := setupPolynomial k j m (Fintype.card (BaseLabel t)) (Fintype.card (Torus s)) A B pad
    refine ⟨poly + 128*(Polynomial.X+1)^2,fun x => ?_⟩
    obtain ⟨G,q,fq,hq,ht,_,_,_,hu,_,_,_,run⟩ := family x.circuit
    have ha := select_eq A B G q hq ht hu
    have bound := (run.2 (x.bits G)).1
    simp only [construct,Request.width,ha,poly,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one,setup_eval]
    exact Nat.add_le_add_right bound _
  · intro x
    obtain ⟨G,q,fq,hq,ht,h₁,h₂,_,hu,h₃,h₄,⟨i,hi,hr⟩,run⟩ := family x.circuit
    have ha := select_eq A B G q hq ht hu
    obtain ⟨_,he,hv⟩ := run.2 (x.bits G)
    refine ⟨⟨G,q,fq,hq⟩,(publicRun e m A B G q hq (x.bits G)).ret,?_,h₁,h₂,h₃,h₄,
      ⟨i,he.trans hi,hr⟩,hv⟩
    simp only [construct,Request.width,ha]

end
end PcpForPpad.Outer
