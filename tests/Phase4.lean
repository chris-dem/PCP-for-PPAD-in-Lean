import PcpForPpadFormalizationAndCleanup

open PcpForPpad PcpForPpad.Geo
open PcpForPpad.Geo.Kind

namespace GeometryTest
noncomputable section

-- One ordinary edge. The public source has no incoming graph edge.
def path : PathData 1 where
  valid _ := true
  source _ := false
  prev u := if u 0 then some (fun _ => false) else none
  next u := if u 0 then none else some (fun _ => true)

lemma regular : Regular path := by
  refine ⟨⟨rfl,rfl,rfl,?_,?_⟩,?_⟩
  · intro u v _ h
    cases hu : u 0 <;> simp [path,hu] at h
    subst v
    exact ⟨rfl,by simp [path]; funext j; fin_cases j; exact hu.symm⟩
  · intro u v _ h
    cases hv : v 0 <;> simp [path,hv] at h
    subst u
    exact ⟨rfl,by simp [path]; funext j; fin_cases j; exact hv.symm⟩
  · intro u _
    cases hu : u 0 <;> simp [path,hu]
    intro h
    have := congrFun h 0
    simp [hu] at this

def code (u : Word 1) (_ : Unit) := u 0

lemma separated : Separated path code 1 := by
  refine ⟨zero_lt_one,le_rfl,?_⟩
  intro u v _ _ h
  have he : u 0 ≠ v 0 := fun eq => h (funext fun j => by fin_cases j; exact eq)
  simp [relDist,code,he]

lemma scales : Scales 1 (1/64) (1/32768) := by
  constructor <;> norm_num

example (x : Base Unit) (hx : inCube x)
    (hf : FarFromEndpoints path.endpoint (endpoint path code (1/64)) (1/32768) x) :
    (1/65536:ℝ)*(1/32768) ≤ baseNorm (clipE (-1) 2
      (x + (1/32768:ℝ) • field path code (1/64) (1/32768) x)-x) := by
  have h := ((geometry regular separated scales).2.2 x hx hf).2 (1/32768)
    ⟨by norm_num,le_rfl⟩
  norm_num at h ⊢
  exact h

example (i : Unit) : endpoint path code (1/64) (fun _ => true) (0,i) = 1 :=
  first path code _ _ _

-- Test both ends of a rounded corner on the same straight frames.
def w : Leg 1 := (write,path.source,fun _ => true)
def u : Leg 1 := (up,path.source,fun _ => true)
example : arc code (1/64) w u 0 = line code w (1-1/64) := arc_zero ..
example : arc code (1/64) w u 1 = line code u (1/64) := arc_one code _ rfl
example : dot (Leg.dir code w) (Leg.dir code u) = 0 := by
  have he := Leg.edge_of_next regular regular.1.source_valid (v := fun _ => true) rfl
  exact Leg.orthogonal (e := w) (f := u) he he (.inl rfl)

-- A disjoint two-cycle still has an ordinary junction fillet.
def flip (u : Word 2) : Word 2 := ![u 0,!(u 1)]
def cyclePath : PathData 2 where
  valid _ := true
  source := ![false,false]
  prev v := if v 0 || v 1 then some (flip v) else none
  next v := if v 0 || !(v 1) then some (flip v) else none
def leftV : Word 2 := ![true,false]
def rightV : Word 2 := ![true,true]
lemma outbound : Leg.edge cyclePath leftV rightV :=
  ⟨rfl,rfl,rfl,rfl,fun h => by have := congrFun h 1; contradiction⟩
lemma inbound : Leg.edge cyclePath rightV leftV :=
  ⟨rfl,rfl,rfl,rfl,fun h => by have := congrFun h 1; contradiction⟩
example : arc id (1/64) (down,leftV,rightV) (write,rightV,leftV) (1/2) ∈
    curve cyclePath id (1/64) :=
  arc_mem (e := (down,leftV,rightV)) (f := (write,rightV,leftV)) outbound inbound
    rfl ⟨by norm_num,by norm_num⟩

-- The top lies on the vertical and the clipped step moves away from the face.
example {β : ℝ} (hb : β ∈ Set.Ioc (0:ℝ) (1/32768)) :
    (1/32768:ℝ)/2*β ≤ baseNorm (clipE (-1) 2 (top path code +
      β • formula (1/32768) (top path code) (top path code) (line code (entry path) 0)) -
      top path code) := by
  have hh : baseNorm (top path code - (line code (entry path) 0).1) = 0 := by
    change baseNorm (top path code - top path code) = _
    simp [norm_scale]
  apply upper_face scales _ (top_cube _ _) (by rw [top_height]; norm_num) (by rw [hh]; norm_num) hb
  exact ⟨line_mem (entry_valid path) ⟨le_rfl,by norm_num⟩,
    fun _ _ => hh.trans_le (nn _)⟩

example : seed (WithLp.toLp 2 (fun _ : Fin 4 × Unit => (2/5:ℝ))) (2/5) false () = true := by
  simp [seed,block]
example : roundHalf (1/2) = true := by simp [roundHalf]

-- The two public pieces survive rejection. A missing predecessor disables the junction.
#guard active false false false 8
#guard active false false false 9
#guard !(active false false false 7)
#guard !(active true false false 7)
#guard active true true true 7
#guard Fintype.card (Wire 3 2) == 81

example (v : Index 0 → ℝ) :
    active false false false (select false false false v).1 :=
  (selected _ _ _ v).1

-- The numerical output is bounded even on invalid rows and default branches.
example (T : Table 0 0) : |T.estimate 0 1 0 0 0| ≤ (bound 1 : ℝ) :=
  (T.total _ _ _ _ _).1

example : Nonempty (Dictionary path code (1/32768)) := dictionary_exists separated scales

#print axioms PcpForPpad.Geo.decode
#print axioms PcpForPpad.Geo.geometry
#print axioms PcpForPpad.Geo.coverage
#print axioms PcpForPpad.Geo.procedures
#print axioms PcpForPpad.Geo.physical_total
#print axioms PcpForPpad.Geo.geometry_spec
#print axioms PcpForPpad.Geo.access_spec

end
end GeometryTest
