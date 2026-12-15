import PcpForPpadFormalizationAndCleanup.Outer.Codes.Construction
import PcpForPpadFormalizationAndCleanup.Outer.Codes.Packed

namespace PcpForPpad.Outer
open Walk
noncomputable section

variable {V D K : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  [Field K] {r : ℕ} (L : IndexGroup r) [DecidableEq L.Bit] [DecidableEq L.H]

/-- All input-dependent data for the packed code. One set of matrices works
for every tuple of slot types, including repeated slots.
Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
def Prepared (P : Walk V D) (l : ℝ) (K : Type) [Field K] :=
  ∃ (a : V × D → Gamma L.perm) (par : Tag (Fintype.card D / 16) ↪ D),
    (cayley a).Contracts l ∧ Nonempty (Info (V := V) par) ∧
    ∀ e : Fin 3 → Bits L.Bit, ∃ x : Variables (Fintype.card D / 16) D → K,
      (∀ b, FullMinors (scalarMatrix x b)) ∧ allSlots L.perm K e a P par x

/-- The properties of the actual public data used by the encoder.
Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
def Public.Valid (P : Walk V D) (l : ℝ) (f : Fin 3 → Bits L.Bit)
    (out : Public V D (Gamma L.perm) K) :=
  (cayley out.labels).Contracts l ∧ Nonempty (Info (V := V) out.par) ∧
  (∀ b, FullMinors (scalarMatrix out.checks b)) ∧ allSlots L.perm K f out.labels P out.par out.checks

/-- The order of quantifiers fixes the local walk, the agreement and
the outer degree before choosing the padding and before seeing any input.
Paper: `thm:outer-codes`.

[Final Version, Outer codes, p. 29](../../../paper/PCP-for-PPAD-final.pdf#page=29) -/
theorem outer_family (hg : TernaryGoldbachEventually) (bg : BGElementaryGap)
    (hl : LinnikPowTwo) (mg : MGGNumericalRadius) :
    ∃ (p : OuterParams) (t s : ℕ) (_ : NeZero s) (k j m : ℕ) (e : Repetition s t k j) (C A B : ℕ),
      p.d₀ = 16^t ∧
      p.agreement = agreementConstant p.d₀ (delta p.l₀) ∧
      ((mgg s).half.power t).Contracts p.l₀ ∧
      Fintype.card (Torus s × BaseLabel t) = p.d₀ * s^2 ∧
      ∀ {n : ℕ} (I : EOLCircuitInstance n),
        let r := padded (tapeLog I) C
        let M := 12 * 2^(C+2) * I.N
        ∃ (G : IndexGroup r) (q : ℕ) (_ : Fact q.Prime) (hq₂ : 2 < q),
          (findBlocks r).ret = some (G.a,G.b,G.c) ∧
          4 * Macro.height I ≤ 2^r ∧ 2^r ≤ M ∧ Nat.card (Gamma G.perm) ≤ M * r^9 ∧
          (findPrime (2^r) (A*(2^r)^B)).ret = some q ∧ 2^r < q ∧ q ≤ A*(2^r)^B ∧
          (∃ i, findRoot q (2^r) = some i ∧
            IsPrimitiveRoot (algebraMap (ZMod q) (GaloisField q 4) i) (2^r)) ∧
          ∀ [DecidableEq G.Bit] [DecidableEq G.H],
            Prepared G ((mgg s).half.power t) p.spectral (GaloisField q 4) ∧
            ∀ f : Fin 3 → Bits G.Bit, let run := publicRun e m A B G q hq₂ f
              run.time ≤ constructionBudget k j m (Fintype.card (BaseLabel t))
                (Fintype.card (Torus s)) A B M ∧
              run.ret.root = findRoot q (2^r) ∧
              Public.Valid G ((mgg s).half.power t) p.spectral f run.ret := by
  obtain ⟨p,t,s,hs,k,j,m,e,hp,he,hbase,hsize,walks⟩ := uniform bg mg
  let d := Fintype.card (BaseLabel t)
  let v := Fintype.card (Torus s)
  obtain ⟨R,hR⟩ := field_cutoff d (d/16) (4*(d/16)*v)
  obtain ⟨C,hC,layouts⟩ := layout hg (R+2)
  obtain ⟨A,B,primes⟩ := prime_search hl
  refine ⟨p,t,s,hs,k,j,m,e,C,A,B,hp,he,hbase,hsize,fun {n} I => ?_⟩
  let r := padded (tapeLog I) C
  have hr : R ≤ r := by unfold r padded; omega
  obtain ⟨G,hG,hlo,hhi⟩ := layouts I
  obtain ⟨_,q,hq,hprime,hmod,hm,hq'⟩ := primes r
  have fq : Fact q.Prime := ⟨hprime⟩
  obtain ⟨i,_,hi,_,hi'⟩ := root_search q (by positivity : 0 < 2^r) hm hmod
  have hq2 : 2 < q := by
    have hr' : 1 ≤ r := by have := G.size; change G.a+G.b+G.c+3 = r at this; omega
    exact lt_of_le_of_lt (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr') hm
  let M := 12 * 2^(C+2) * I.N
  have hM : 2^r ≤ M := (tape_padding I (C := C) (by omega)).2.2.2.2.2
  refine ⟨G,q,fq,hq2,hG,hlo,hM,hhi,hq,hm,hq',⟨i,hi,hi'⟩,fun [_] [_] => ?_⟩
  obtain ⟨ht,ha,_⟩ := walks G hM
  have hv := reserve (V := Torus s) (Listing.baseOrder t)
  have hc := fun f => public_spec e m A B G q hq2 f hM hq' ht (hR r hr q hm)
  refine ⟨⟨repeatLabels e m G,reserved (Listing.baseOrder t),ha,hv,fun f =>
    ⟨(publicRun e m A B G q hq2 f).ret.checks,(hc f).2⟩⟩,
    fun f => ⟨(hc f).1,rfl,ha,hv,(hc f).2⟩⟩

end
end PcpForPpad.Outer
