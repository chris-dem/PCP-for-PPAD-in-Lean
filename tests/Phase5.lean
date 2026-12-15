import PcpForPpadFormalizationAndCleanup

open PcpForPpad PcpForPpad.Outer
open scoped Matrix

namespace Phase5
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

-- The two binary blocks are independent even though the primes coincide.
def small : IndexGroup 10 := ⟨2,2,3,⟨by decide⟩,⟨by decide⟩,⟨by decide⟩,rfl⟩
example : (findBlocks 10).ret = some (2,2,3) := by decide
example : Nat.card (Factor 2) = 6 := (factor_count 2).trans (by decide)
example : Nat.card small.Bit = 10 := small.sizes.1
example : Nat.card (Gamma small.perm) ≤ 2^10 * 10^9 := small.order.2
example (x : Gamma small.perm) : (coords small.perm).symm (coords small.perm x) = x :=
  (coords small.perm).symm_apply_apply _
example (x : Gamma small.perm) : (standard small.perm).symm (standard small.perm x) = x :=
  (standard small.perm).symm_apply_apply _
example (x : Bits (Fin 2)) : walsh (ZMod 5) 0 x = 1 := by simp [walsh,dotBit]

-- In characteristic two the transposition has annihilator (X + 1)^2.
example : Seeds.width (Equiv.swap (0 : Fin 2) 1) ![1,0] 2 := by
  constructor
  · intro y
    refine ⟨y,?_⟩
    funext i
    fin_cases i <;> simp [Seeds.observations, Seeds.sample, Fin.sum_univ_two]
  · intro h
    have := Fintype.card_le_of_surjective _ h
    norm_num [Bits,ZMod.card] at this

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
example : findRoot 5 4 = some 2 := by decide
example : (extensionRun 5 (by decide) 4).ret.1 = some 2 := by
  change findRoot 5 4 = some 2
  decide
example : (FieldData.tower 5 (by decide)).listing.size = 625 :=
  (FieldData.order 5 _).trans (by decide)
example : ¬IsSquare ((FieldData.prime 5 (by decide)).parameter 1) :=
  ((FieldData.prime 5 (by decide)).search_spec 1).2
example : (Listing.sites small).size = 2^10 * (6 * (6 * 24)) := by
  classical
  rw [Listing.size_eq,← Nat.card_eq_fintype_card,small.order.1]
  simp only [IndexGroup.H,small,Nat.card_prod,factor_count]
  decide
example (i : Paired Bool 2) : pairWords (fun _ => (1 : Multiplicative (ZMod 2))) 2 i.swap =
    (pairWords (fun _ => (1 : Multiplicative (ZMod 2))) 2 i)⁻¹ := by simp [pairWords]
example : rankTest 1 (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = false := by
  rw [Bool.eq_false_iff,Ne,rank_iff]
  intro h
  have he : (0 : Fin 1 → ZMod 2) = 1 := h (by simp)
  exact zero_ne_one he
example : rankTest 1 (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = true := by
  rw [rank_iff]
  intro x y he
  simpa using he
example : ¬FullMinors (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
  intro h
  simpa using h (Function.Embedding.refl _)

def rep : LocalCode (Fin 3) (ZMod 2) := ⟨[![1,1,0],![0,1,1]]⟩
def received : Fin 3 → Bool → ZMod 2 := ![0,fun _ => 1,fun _ => 1]
example : rep.joint (U := Empty) 0 := by intro u; cases u
example : rep.usable 2 received (fun _ _ => 1) = true := by decide
example : rep.usable 1 received (fun _ _ => 1) = false := by decide
lemma rep_distance : Separated rep.valid 1 := by
  have constant (x : Fin 3 → ZMod 2) (h : rep.valid x) : ∀ i, x i = x 1 := by
    have a := h ![1,1,0] (by simp [rep])
    have b := h ![0,1,1] (by simp [rep])
    simp [Fin.sum_univ_succ] at a b
    have hz : ∀ t : ZMod 2, -t = t := by decide
    intro i
    fin_cases i
    · exact (eq_neg_of_add_eq_zero_left a).trans (hz _)
    · rfl
    · exact (eq_neg_of_add_eq_zero_right b).trans (hz _)
  intro x y hx hy hn
  have h : ∀ i, x i ≠ y i := by
    intro i e
    exact hn (funext fun j => by rw [constant x hx j,constant y hy j,
      ← constant x hx i, ← constant y hy i, e])
  simp [Walk.density,Walk.hit,h]

example : rep.decode (Equiv.refl _) 1 2 received 0 false = 1 := by
  have hd := rep_distance
  have ok := (LocalCode.usable_iff rep 2 received (fun _ _ => 1)).mp (by decide)
  have hk : ⌈(1:ℝ)/2 * Fintype.card (Fin 3)⌉₊ = 2 := by norm_num
  have near : Walk.density {i | received i ≠ (fun _ : Bool => (1 : ZMod 2))} < 1/2 := by
    rw [← LocalCode.threshold_iff,hk,hammingDist_comm]
    exact ok.1
  have got := rep.decode_correct (Equiv.refl _) 1 hd received _ ok.2 near
  rw [hk] at got
  rw [got]
example : rep.decode (Equiv.refl _) 1 0 received 2 true = 0 := by decide
example : LocalCode.retained 3 1 = [[0,1,2]] := by decide
example : majority ![true,false] = false := by decide
example : majority ![false,true,true] = true := by decide
example : parse (none : Symbol (Fin 3) Bool Unit (ZMod 2)) = (0, fun _ => false) := rfl

noncomputable def repeated : Walk Bool Bool := fun _ => Equiv.swap false true
example (x : Bool) : reads repeated (true,true) x = reads repeated (false,false) x := by
  cases x <;> rfl
example : nextSet repeated 1 ∅ = ∅ := by
  ext i
  simp [nextSet, Walk.heavy, Walk.avg, Walk.hit]
example : Fintype.card (Fin 3 → Bool × Bool) = 64 := by simp
example (x : Bool) : reads repeated (true,false) x = reads repeated (true,true) x := rfl

-- Fixed width, a nonzero pad bit, and overlong or truncated data.
example (i : Fin 3) : unpack (Equiv.refl _) 2 (wire (Equiv.refl _) 2 i) = some i :=
  (unpack_iff ..).mpr rfl
example : unpack (Equiv.refl (Fin 3)) 2 [false,false,false,true,false] = none := by decide
example : unpack (Equiv.refl (Fin 3)) 2 [true] = none := by decide
example : unpack (Equiv.refl (Fin 3)) 2 (List.replicate 6 false) = none := by decide

-- A genuine selector with all four parity tags and a repeated base walk.
noncomputable def tagId : Tag 1 ↪ Tag 1 := Function.Embedding.refl _
example : ∃ x, Function.Bijective (parityFamily true
    (fun _ _ => Equiv.swap false true)
    (fun _ _ _ => LinearEquiv.refl (ZMod 2) (ZMod 2)) tagId x) :=
  selector _ _ _ _

-- The zero-parity case exercises both orders even when no solve is needed.
def freeSystem : System Unit Empty (ZMod 2) (ZMod 2) := ⟨fun p => nomatch p⟩
def freeCode : OuterCode Unit Empty (ZMod 2) (ZMod 2) := ⟨freeSystem,freeSystem⟩
lemma freeLaws : freeCode.OuterCodeLaws := by
  have h : Function.Bijective freeSystem.parity :=
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  exact ⟨h,h,fun p => nomatch p⟩
example (x : Unit → Unit → ZMod 2) : freeCode.fill freeLaws x =
    fun a b => freeSystem.extend freeLaws.2.1
      (fun j => freeSystem.extend freeLaws.1 (fun i => x i j) a) b :=
  freeCode.orders freeLaws x

abbrev mixed : Fin 4 → Slot := ![none,some (0,true,false),some (1,true,true),some (0,true,false)]
example : mixed 1 = mixed 3 := rfl
example {I H : Type} [Group H] [Fintype I] [Fintype H] [DecidableEq H]
    (ρ : H →* Equiv.Perm I) (e : Fin 3 → Bits I)
    (a : Bool × Bool → Gamma ρ) (i j : Bool × Bool) :
    Function.Commute (bundleMap ρ (ZMod 2) e a mixed true i)
      (bundleMap ρ (ZMod 2) e a mixed false j) := bundle_commute ρ (ZMod 2) e a mixed i j

-- Local validity alone misses a disagreement on the matching edge.
noncomputable def plain : Square (Multiplicative (ZMod 2)) Bool Unit (ZMod 2) :=
  cayleySquare (fun _ => 1) (fun _ _ => LinearEquiv.refl _ _) (fun _ _ => ⟨[]⟩)
    (fun _ _ _ => rfl)
def isolated : Grid (Multiplicative (ZMod 2)) Bool Unit (ZMod 2) :=
  fun v i _ _ => if v.1 = 0 ∧ i then 1 else 0
example : 1 ∈ plain.reject isolated := by
  refine ⟨0,Or.inr ⟨Sum.inl true,?_⟩⟩
  intro he
  have e := congrFun (congrFun he false) ()
  exact one_ne_zero (show (1 : ZMod 2) = 0 from e)

def different : Grid (Multiplicative (ZMod 2)) Bool Unit (ZMod 2) := fun _ _ j _ => if j then 1 else 0
example : 1 ∈ plain.duplicateErrors Set.univ different := by
  refine Or.inl ⟨0,Or.inl rfl,true,Set.mem_univ _,false,Set.mem_univ _,?_⟩
  intro he
  exact one_ne_zero (show (1 : ZMod 2) = 0 from congrFun (congrFun he true) ())

-- Concentrating every repeated label on one corrupt address forces a heavy vertex.
example : false ∈ nextSet repeated 1 {true} := by
  left
  change (1:ℝ)/2 ≤ repeated.avg (Walk.hit {true}) false
  norm_num [Walk.avg,repeated,Walk.hit]

-- Two well-formed symbols with equal data and distinct control bits.
example {n : ℕ} (e : Alphabet Bool Unit Unit (ZMod 2) ≃ Fin n)
    (v w : Multiplicative (ZMod 2)) (h : v ≠ w) :
    let x := fun k => wire e 2 (0,fun _ => decide (k = v))
    testWire plain Set.univ e 2 (fun _ => Equiv.swap v w) x v = true := by
  intro x
  have he (k) : receive e 2 x k = (0,fun _ => decide (k = v)) := by
    have hu : unpack e 2 (x k) = some (0,fun _ => decide (k = v)) := (unpack_iff ..).mpr rfl
    simp [receive,hu,parse]
  apply (testWire_iff ..).mpr
  refine Or.inr ⟨true,?_⟩
  rw [Equiv.swap_apply_left,he,he]
  intro bad
  simpa [h.symm] using congrFun bad ()
example : testCentre plain Set.univ isolated 1 = true :=
  (testCentre_iff ..).mpr (Or.inl (by
    refine ⟨0,Or.inr ⟨Sum.inl true,?_⟩⟩
    intro he
    exact one_ne_zero (show (1 : ZMod 2) = 0 from congrFun (congrFun he false) ())))
example : testCentre plain Set.univ 0 1 = false := by
  rw [Bool.eq_false_iff,Ne,testCentre_iff]
  simp [Square.jointReject,Square.reject,Square.duplicateErrors,Direction.mismatch,
    Direction.lineError,Repair.Checks.rejects,Square.checks,Sum.exists,Direction.fails,
    localTable,LocalCode.joint,LocalCode.valid,transpose]
  repeat' constructor

-- Targets 0 and 1 can give different answers for the shared address 2.
-- The repeated self-reads at each target must agree.
def triangle : Walk (Fin 3) (Fin 3) := ![Equiv.refl _,Equiv.refl _,Equiv.addRight 1]
lemma light_triangle (v : Fin 3) (hv : v ≠ 2) : v ∉ nextSet triangle 1 {2} := by
  fin_cases v <;> try contradiction
  all_goals
    simp only [nextSet,Set.mem_union,Walk.heavy,Set.mem_ofPred,Walk.avg,
      Fintype.expect_eq_sum_div_card,Fin.sum_univ_succ]
    norm_num [Walk.back,Walk.hit,Set.indicator,triangle]
  split <;> norm_num

-- A malformed symbol is the forward neighbor of 1 and the inverse neighbor of 0.
-- Both remaining sites recover all four rows and the repeated control bit.
def ones : Packed (Fin 3) (Fin 3) (Unit → ZMod 2) := fun _ _ _ _ => 1
def damaged (v : Fin 3) : Symbol (Fin 3) Unit Unit (ZMod 2) :=
  if v = 2 then none else canonical ones (fun _ => true) v

example (v : Fin 3) (hv : v ≠ 2) :
    step triangle (correct (fun _ => Equiv.refl _) (fun _ => rep) (Equiv.refl _) 1 2)
      damaged v = canonical ones (fun _ => true) v := by
  have he : (checkedAxis triangle (fun _ => Equiv.refl _) (fun _ => rep)).Exact ones := by
    constructor
    · intro k s u
      change rep.valid (fun _ => 1)
      intro row hr
      simp only [rep,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> norm_num [Fin.sum_univ_succ] <;> decide
    · intro k s
      funext i
      simp [Axis.suggest,Axis.pull,checkedAxis]
      rfl
  have hx : agrees {2} damaged (canonical ones (fun _ => true)) := by
    intro k hk
    exact ite_eq_right hk
  have ok := correction_confines triangle (fun _ => Equiv.refl _) (fun _ => rep)
    (Equiv.refl _) 1 (le_refl 1) (fun _ => rep_distance) he (fun _ : Unit => true)
    {2} damaged hx v (light_triangle v hv)
  rw [show ⌈(1:ℝ)/2 * Fintype.card (Fin 3)⌉₊ = 2 by norm_num] at ok
  exact ok

example (v : Fin 3) (hv : v ≠ 2) (guess : Bool) :
    ∃ x : Fin 3 → Bool, agrees {2} x (fun _ => false) ∧
      ∀ i, x ((reads triangle).power 1 i v) =
        if (reads triangle).power 1 i v = 2 then guess else false := by
  have hc : confines triangle (fun _ => false) 1 (fun _ => false) :=
    fun _ _ _ _ _ => rfl
  have h := light_triangle v hv
  obtain ⟨x,hx,he,_⟩ := hc.cone {2} 1 v h
    (fun i => if (reads triangle).power 1 i v = 2 then guess else false)
    (fun _ _ h => by rw [h]) (fun i hi => by simp [show (reads triangle).power 1 i v ≠ 2 from hi])
  exact ⟨x,hx,he⟩

#print axioms PcpForPpad.Outer.construction
#print axioms PcpForPpad.Outer.Public.Valid.codes
#print axioms PcpForPpad.Outer.setup_eval
#print axioms PcpForPpad.Outer.public_storage
#print axioms PcpForPpad.Outer.public_spec
#print axioms PcpForPpad.Outer.Prepared.codes
#print axioms PcpForPpad.Outer.run_spec
#print axioms PcpForPpad.Outer.outer_family
#print axioms PcpForPpad.Outer.bundle_laws
#print axioms PcpForPpad.Outer.complete_test
#print axioms PcpForPpad.Outer.code_proximity
#print axioms PcpForPpad.Outer.recover_grid
#print axioms PcpForPpad.Outer.expansion
#print axioms PcpForPpad.Outer.tensor_agreement
#print axioms PcpForPpad.Outer.choose_checks
#print axioms PcpForPpad.Outer.OuterCode.orders
#print axioms PcpForPpad.Outer.Square.proximity
#print axioms PcpForPpad.Outer.recover
end Phase5
