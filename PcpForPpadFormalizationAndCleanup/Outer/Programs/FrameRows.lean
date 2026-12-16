import PcpForPpadFormalizationAndCleanup.Outer.Programs.Validity
import PcpForPpadFormalizationAndCleanup.Outer.Programs.Rows

namespace PcpForPpad.Outer.Program
open Macro Finset Polynomial
noncomputable section

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
structure Test where
  op : Bool → Bool → Bool
  x : Bool
  y : Bool
  out : Bool

namespace Test
variable {ℓ n : ℕ} (K : Type) [Field K]

/-- Auxiliary. -/
def holds (t : Test) := t.op t.x t.y = t.out

/-- Auxiliary. -/
abbrev Term := Option (Bool × Bool)

/-- Auxiliary. -/
def factors (t : Test) : Term → Fin 3 → K
  | none => ![-flag K t.out,1,1]
  | some (a,b) => ![flag K (t.op a b),literal a (flag K t.x),literal b (flag K t.y)]

/-- Auxiliary. -/
def arrays (t : Address ℓ → Test) (s : Term) (i : Fin 3) : ArrayK ℓ K :=
  fun j => factors K (t j) s i

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem evaluate (t : Address ℓ → Test) (j : Address ℓ) :
    equation (fun _ => 1) (fun _ => univ) (arrays K t) j = 0 ↔ (t j).holds := by
  have he (a b) : flag K a = flag K b ↔ a = b := by
    cases a <;> cases b <;> simp [flag]
  rw [equation,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [one_mul,Fin.prod_univ_three,arrays,factors,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one,mul_one]
  change -flag K (t j).out + gate (t j).op (flag K (t j).x) (flag K (t j).y) = 0 ↔ _
  rw [gate_value,neg_add_eq_zero,he,eq_comm]
  rfl

/-- Auxiliary. -/
def checks (r : Record) (b : Body) (w : Bool) : Fin 3 → Test :=
  let v := b r.dest.1 r.dest.2
  let a := peek b (r.arg false)
  let c := peek b (r.arg true)
  let z := w && r.cmp.isSome
  ![⟨fun _ _ => w,false,false,v.2⟩,
    ⟨fun x y => w && r.op x y,a,c,v.1⟩,
    ⟨fun x y => z && r.op x y,a,c,z && peek b r.cmp⟩]

lemma checks_iff (r : Record) (b : Body) (w : Bool) :
    (∀ i, (checks r b w i).holds) ↔
      b r.dest.1 r.dest.2 = (if w then (r.bit b,true) else (false,false)) ∧ r.accept b w := by
  have hi (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
    ⟨fun h => ⟨h 0,h 1,h 2⟩,by rintro ⟨a,b,c⟩ i; fin_cases i <;> assumption⟩
  rw [hi]
  cases w <;> cases h : r.cmp <;>
    simp [checks,holds,Record.accept,h,Prod.ext_iff,Record.bit] <;> grind

variable (I : EOLCircuitInstance n) (p : Phase) (k : ℕ) (b : Body)
  (ord : Address ℓ ≃ Fin (height I)) (ω : K)

/-- Auxiliary. -/
def batch (i : Fin 3) (j : Address ℓ) :=
  checks (record I p (ord j)) b (decide ((ord j).val < k)) i

/-- Auxiliary. -/
def residue (i : Fin 3) :=
  remainder ω (fun _ => 1) (fun _ => univ) (arrays K (batch I p k b ord i))

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem batch_exact (h : IsPrimitiveRoot ω (2^ℓ)) (h2 : (2:K) ≠ 0) :
    (∀ i, residue K I p k b ord ω i = 0) ↔ passes I p k b := by
  simp only [residue,rows _ _ _ _ h h2,evaluate,batch]
  rw [forall_comm]
  have he (j : Fin (height I)) :
      (∀ i, (checks (record I p j) b (decide (j.val < k)) i).holds) ↔
      b (side p) (site I p j) = cell I p j (decide (j.val < k)) b ∧
        Macro.Flag I p j (decide (j.val < k)) b := by
    rw [checks_iff,bit_read,(record_spec I p j _ b).2]
    rfl
  simp only [he]
  constructor
  · intro ht j
    obtain ⟨i,rfl⟩ := ord.surjective j
    exact ht i
  · exact fun ht j => ht (ord j)

/-- Paper: `lem:outer-wiring`.

[Final Version, Wiring certificates, p. 33](../../../paper/PCP-for-PPAD-final.pdf#page=33) -/
theorem frame_exact (h : IsPrimitiveRoot ω (2^ℓ)) (h2 : (2:K) ≠ 0)
    (hk : k ≤ height I) (hb : ∀ t, Bounded (height I) (b t)) :
    ((∀ i, residue K I .fill (height I) (selfBody I (anchor p b)) ord ω i = 0) ∧
     (∀ i, residue K I p k b ord ω i = 0)) ↔ At I p k b := by
  rw [batch_exact _ _ _ _ _ _ _ h h2,batch_exact _ _ _ _ _ _ _ h h2,passes_iff I p k b hk hb]

end Test
end
end PcpForPpad.Outer.Program
