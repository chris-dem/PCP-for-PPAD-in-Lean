import PcpForPpadFormalizationAndCleanup

open PcpForPpad PcpForPpad.Walk Finset
open scoped BigOperators

-- A loop for every label, with multiplicity.
def loops : Walk Bool (Fin 3) := fun _ => Equiv.refl _
example (f : Bool → ℝ) : loops.avg f = f := by
  ext; simp [avg, loops]
example (P : Walk Bool (Fin 3)) (c : ℝ) : P.avg (fun _ => c) = fun _ => c :=
  P.constant c
example (P : Walk Bool (Fin 3)) (x : Bool) :
    P.avg (fun b => if b then 2 else -1) x ∈ Set.Icc (-1 : ℝ) 2 := by
  apply P.interval
  intro b; cases b <;> norm_num

#print axioms PcpForPpad.Walk.Contracts.rows

#guard loops.power 0 Fin.elim0 true
#guard Fintype.card (Fin 3 → Fin 3) == 27
#guard (loops.product loops) (true,0,1) (false,true) == (false,true)
example : loops.Contracts 1 := fun f _ => by simpa using loops.nonexpansive f
example (f : Bool → ℝ) : (loops.copies (Fin 7)).avg f = loops.avg f := copies_avg loops f
#print axioms PcpForPpad.Walk.product_contracts

-- A uniform translation sends one corrupted site to density 1/64 at every vertex.
def translations : Walk (Fin 64) (Fin 64) := fun j => Equiv.addRight j
theorem translation_bound : translations.Contracts 0 := by
  intro f hf
  have he : translations.avg f = 0 := by
    ext x
    exact (Fintype.expect_equiv (Equiv.addLeft x) _ f (fun _ => rfl)).trans hf
  rw [he]; simp [vec]
example : (translations.product translations).Contracts (1/2) := by
  simpa using product_contracts translations translations translation_bound translation_bound
    le_rfl le_rfl
example : (translations.transport (Equiv.addRight 5)).Contracts 0 :=
  translation_bound.transport _
example : (translations.power 3).Contracts 0 := by
  simpa using translation_bound.power le_rfl 3
example : density (translations.heavy {0} (1/8)) ≤ density ({0} : Set (Fin 64))/16 := by
  apply translation_bound.sixteenth _ le_rfl _ (by norm_num) (by norm_num)
  rw [density_card, show (univ.filter (· ∈ ({0} : Set (Fin 64)))).card = 1 by decide]; norm_num
example : density (translations.heavy ∅ (1/8) ∪ translations.back.heavy ∅ (1/8)) ≤ 0 := by
  have h : density (∅ : Set (Fin 64)) = 0 := by simp [density, hit]
  have he := translation_bound.outer ∅ (δ := 1/4) (by norm_num)
    (by rw [h]; norm_num) (by norm_num) (by norm_num)
  rw [h, zero_div, show (1:ℝ)/4/2 = 1/8 by norm_num] at he
  exact he

#print axioms PcpForPpad.Walk.Contracts.bilinear
#print axioms PcpForPpad.Walk.Contracts.outer

-- Even when every input is the same site, the circuit has sixteen ports.
#guard (List.ofFn (fun j => (mgg 1) j (0,0))).all (· == (0,0))
#guard (mgg 4) 2 (3,1) == (2,1)
#guard (mgg 6) 7 (2,1) == (2,2)
#guard (List.ofFn (fun j => (mgg 6) (twin j) ((mgg 6) j (2,1)))).all (· == (2,1))
example (x : Rep (Fin 4 × Bool) (Torus 4)) (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    ∀ i, replicaOperator 4 Bool x i ∈ Set.Icc (0:ℝ) 1 :=
  ((mgg 4).half.rows (Fin 4 × Bool)).interval h
example (v : Torus 1) :
    Fintype.card {p : (Bool × Fin 8) × Torus 1 // (mgg 1).half p.1 p.2 = v} = 16 := by
  rw [incoming]; simp
example (L : Layout) (h : L.lastCopy+1 = 4*4) (m : MGGNumericalRadius) :
    Mixing (((mgg 4).half.transport (squareIndex 4 L h)).rows (Fin 4 × L.Bit)).op (1/100) :=
  layout_mixing 4 m L h
example (s : ℕ) [NeZero s] (m : MGGNumericalRadius) (ι : Type) [Fintype ι] [Nonempty ι]
    (x : Rep (Fin 4 × ι) (Torus s)) (hx : inCube x)
    (F : Finset ((Fin 4 × ι) × Torus s)) {a θ t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ θ)
    (hg : ∀ i ∉ F, |x i - replicaOperator s ι x i| ≤ a)
    (hf : (F.card : ℝ) ≤ θ * Fintype.card ((Fin 4 × ι) × Torus s))
    (hb : (2*a+6*Real.sqrt θ)/(1/100) < t) :
    repNorm (x - replicaMean x) < t := by
  have law := replica_mixing s ι m
  exact coarse_sync_lt _ (by norm_num) (by norm_num) law.fixed law.gap x hx
    (((mgg s).half.rows (Fin 4 × ι)).interval hx) F ha ht hg hf hb
#print axioms PcpForPpad.replica_mixing
#print axioms PcpForPpad.layout_mixing

-- Both observations see the same site, but use independent auxiliary bits.
def repeatedTape : Tape (Fin 3) Bool 2 := ![(0,false),(1,true)]
#guard loops.position 0 repeatedTape false == loops.position 1 repeatedTape false
example (f g : Bool → Bool → ℝ) :
    (𝔼 p, loops.observe (0 : Fin 2) f p * loops.observe 1 g p) =
      𝔼 x, smooth f x * smooth g x := by
  rw [two_times _ _ _ (by decide)]
  change (𝔼 x, smooth f x * (loops.power 1).avg (smooth g) x) = _
  rw [power_succ, power_zero]
  simp [avg, loops]
example (c : ℝ) :
    spread (loops.batch (fun _ : Fin 1 => fun _ (_ : Bool) => c)) = 0 := by
  simp [spread, dev, batch, observe]
example : Fintype.card (Tape (Fin 3) Bool 2) = 36 := by rw [tape_card]; norm_num
example : (Law.uniform Bool).moment (fun b => if b then (1:ℝ) else 0) = 1/2 := by
  rw [Law.uniform_moment, Fintype.expect_eq_sum_div_card, Fintype.sum_bool]; norm_num
def stoppedWalk : AnswerTree (Bool × Tape (Fin 3) Bool 2) Bool 2 :=
  fun p i _ => if i = 0 then none else some (loops.position i p.2 p.1)
example (a : Bool → Bool) (x : Bool) :
    (Law.uniform _).prob (fun p => stoppedWalk.query p a 1 = some x) ≤
      ∑ b, (stoppedWalk.hypothetical (Law.uniform _) 1 b).mass (some x) :=
  stoppedWalk.query_bound _ a 1 x
#guard (stoppedWalk.query (false,repeatedTape) id 1).isNone
#guard (stoppedWalk.hypothetical (Law.uniform _) 1 (fun _ => false)).mass (some true) == 1/2
example (F : Fin 1 → Fin 64 → Bool → ℝ) (h : ∀ i x u, F i x u ^ 2 ≤ 1) :
    spread (translations.batch F) ≤ 1 := by
  simpa using translation_bound.batch_variance le_rfl (by norm_num)
    (by norm_num : (0:ℝ) ≤ 1) (by decide) F h
#print axioms PcpForPpad.Walk.confidence
#print axioms PcpForPpad.Walk.polynomial_support
