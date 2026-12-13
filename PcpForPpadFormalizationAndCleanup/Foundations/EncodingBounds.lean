import PcpForPpadFormalizationAndCleanup.Totality

/-! # Complete output lengths, including delimiters and addresses -/
namespace PcpForPpad

/-- Paper: `lem:length`.

[Final Version, Logarithmic lengths, p. 3](../../paper/PCP-for-PPAD-final.pdf#page=3) -/
def bitBound (n : ℕ) := Nat.clog 2 (n + 2)

lemma bitBound_pos (n : ℕ) : 0 < bitBound n := by
  by_contra! h
  have hh : Nat.clog 2 (n + 2) = 0 := Nat.eq_zero_of_le_zero h
  have hp := Nat.le_pow_clog (b := 2) (by decide) (n + 2)
  rw [hh, pow_zero] at hp
  omega

lemma length_bitsLE_le_of_lt_pow (fuel n k : ℕ) (h : n < 2 ^ k) :
    (bitsLE fuel n).length ≤ k := by
  induction fuel generalizing n k with
  | zero => simp [bitsLE]
  | succ f ih =>
    rw [bitsLE]
    split
    · simp
    · cases k with
      | zero => simp at h; omega
      | succ k =>
        rw [pow_succ] at h
        exact Nat.succ_le_succ (ih (n / 2) k (by omega))

/-- Paper: `lem:length`.

[Final Version, Logarithmic lengths, p. 3](../../paper/PCP-for-PPAD-final.pdf#page=3) -/
theorem length_binDigits_le_clog (n : ℕ) : (binDigits n).length ≤ bitBound n := by
  rw [binDigits]
  split
  · exact bitBound_pos n
  · rw [List.length_reverse]
    exact length_bitsLE_le_of_lt_pow _ _ _ (lt_of_lt_of_le (by omega : n < n + 2)
      (Nat.le_pow_clog (by decide : 1 < 2) _))

/-- Paper: `lem:length`.

[Final Version, Logarithmic lengths, p. 3](../../paper/PCP-for-PPAD-final.pdf#page=3) -/
theorem length_selfDelim_le_clog (n : ℕ) : (selfDelim n).length ≤ 2 * bitBound n + 2 := by
  simp only [selfDelim, List.length_append, List.length_flatMap, List.length_cons, List.length_nil]
  rw [List.map_const', List.sum_replicate, smul_eq_mul]
  have := length_binDigits_le_clog n
  omega

lemma length_id_bound {n : ℕ} (i : Fin n) : (selfDelim i).length ≤ 2 * bitBound n + 2 :=
  (length_selfDelim_le_clog i).trans (by
    have hl : bitBound i ≤ bitBound n := Nat.clog_mono_right 2 (by omega)
    omega)

/-- Paper: `lem:length`.

[Final Version, Logarithmic lengths, p. 3](../../paper/PCP-for-PPAD-final.pdf#page=3) -/
theorem length_encodeWire_le {i g : ℕ} (w : Cslib.Circuits.Wire i g) :
    (encodeWire w).length ≤ 1 + (2 * bitBound (max i g) + 2) := by
  cases w with
  | input a =>
    have h : bitBound i ≤ bitBound (max i g) := Nat.clog_mono_right 2 (by omega)
    simp only [encodeWire, List.length_cons]
    have := length_id_bound a
    omega
  | gate a =>
    have h : bitBound g ≤ bitBound (max i g) := Nat.clog_mono_right 2 (by omega)
    simp only [encodeWire, List.length_cons]
    have := length_id_bound a
    omega

/-- Paper: `lem:length`.

[Final Version, Logarithmic lengths, p. 3](../../paper/PCP-for-PPAD-final.pdf#page=3) -/
theorem length_encodeRat_le_bits (q : ℚ) :
    (encodeRat q).length ≤ 2 * (bitBound q.num.toNat + bitBound q.den) + 4 := by
  rw [encodeRat, List.length_append]
  have := length_selfDelim_le_clog q.num.toNat
  have := length_selfDelim_le_clog q.den
  omega

/-- Paper: `lem:length`.

[Final Version, Logarithmic lengths, p. 3](../../paper/PCP-for-PPAD-final.pdf#page=3) -/
theorem length_encodeGate_le {n B : ℕ} (g : Gate ℚ (Fin n))
    (h : ∀ q ∈ g.params, (encodeRat q).length ≤ B) :
    g.encode.length ≤ 4 + 3 * (2 * bitBound n + 2) + B := by
  cases g <;> simp [Gate.params, Gate.encode, Gate.typeCode] at h ⊢
  all_goals grind [length_id_bound]

/-- Paper: `lem:length`.

[Final Version, Logarithmic lengths, p. 3](../../paper/PCP-for-PPAD-final.pdf#page=3) -/
theorem GCircuit.encoding_length_bound (G : GCircuit) {B : ℕ}
    (h : ∀ g ∈ G.gates, ∀ q ∈ g.params, (encodeRat q).length ≤ B) :
    G.M ≤ G.numNodes + 1 + G.gates.length * (4 + 3 * (2 * bitBound G.numNodes + 2) + B) := by
  simp only [GCircuit.M, GCircuit.encode, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  exact Nat.add_le_add_left (length_flatMap_le (f := Gate.encode)
    (fun g hg => length_encodeGate_le g (h g hg))) _

lemma address_log_bound {n v C a : ℕ} (hn : 2 ≤ n) (hv : v ≤ C * n * bitBound n ^ a) :
    bitBound v ≤ (C + 3 + a) * bitBound n := by
  have hl := bitBound_pos n
  have hn' : n ≤ 2 ^ bitBound n :=
    le_trans (Nat.le_add_right n 2) (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hc : C + 2 ≤ 2 ^ (C + 2) := (C + 2).lt_two_pow_self.le
  have ha : 1 ≤ bitBound n ^ a := one_le_pow₀ hl
  apply Nat.clog_le_of_le_pow
  calc
    v + 2 ≤ (C + 2) * n * bitBound n ^ a := by
      rw [add_mul, add_mul]
      nlinarith [Nat.mul_le_mul_right (bitBound n ^ a) hn]
    _ ≤ 2 ^ (C + 2) * 2 ^ bitBound n * (2 ^ bitBound n) ^ a :=
      Nat.mul_le_mul (Nat.mul_le_mul hc hn') (Nat.pow_le_pow_left (bitBound n).lt_two_pow_self.le _)
    _ ≤ 2 ^ ((C + 3 + a) * bitBound n) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith [Nat.mul_le_mul_left C hl]

/-- Paper: `lem:quasilinear`.

[Final Version, Complete size bound, p. 3](../../paper/PCP-for-PPAD-final.pdf#page=3) -/
theorem GCircuit.quasilinear (G : GCircuit) {n C a B d : ℕ} (hn : 2 ≤ n)
    (hs : G.numNodes + 1 + G.gates.length ≤ C * n * bitBound n ^ a)
    (hb : ∀ g ∈ G.gates, ∀ q ∈ g.params, (encodeRat q).length ≤ B * bitBound n ^ d) :
    G.M ≤ (C * (10 + 6 * (C + 3 + a) + B)) * n * bitBound n ^ (a + (d + 1)) := by
  have h := address_log_bound (v := G.numNodes) (C := C) (a := a) hn (by omega)
  have hl := bitBound_pos n
  have hd : 1 ≤ bitBound n ^ d := one_le_pow₀ hl
  let k := 4 + 3 * (2 * bitBound G.numNodes + 2) + B * bitBound n ^ d
  have hk : k ≤ (10 + 6 * (C + 3 + a) + B) * bitBound n ^ (d + 1) := by
    unfold k
    rw [pow_succ, add_mul, add_mul]
    have ht := Nat.mul_le_mul_left (bitBound n ^ d) hl
    have hu := Nat.mul_le_mul_right (bitBound n) hd
    nlinarith [Nat.mul_le_mul_left B ht, Nat.mul_le_mul_left (6 * (C + 3 + a)) hu]
  calc
    G.M ≤ G.numNodes + 1 + G.gates.length * k := G.encoding_length_bound hb
    _ ≤ (G.numNodes + 1 + G.gates.length) * k := by
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by unfold k; omega)) _
    _ ≤ _ := by
      apply (Nat.mul_le_mul hs hk).trans
      rw [pow_add]
      exact le_of_eq (by ring)

open Cslib.Circuits

lemma circuit_size_le {n m : ℕ} (c : Circuit Boolean.signature n m) :
    3 * c.size + m + 6 ≤ (encodeBoolCircuit c).length := by
  have prog {g : ℕ} (p : Program Boolean.signature n g) :
      3 * g ≤ (p.foldl (fun acc l => acc ++ encodeLine l) []).length := by
    induction p with
    | empty => simp
    | gate p l ih =>
      have hc : (boolOpCode l.op).length = 3 := by
        cases l.op with
        | const b => cases b <;> rfl
        | _ => rfl
      rw [Program.foldl_gate, List.length_append, encodeLine, List.length_append, hc]
      omega
  have outs {k g : ℕ} (w : Fin k → Wire n g) :
      k ≤ (List.ofFn fun i => encodeWire (w i)).flatten.length := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hw : 1 ≤ (encodeWire (w 0)).length := by cases w 0 <;> simp [encodeWire]
      rw [List.ofFn_succ, List.flatten_cons, List.length_append]
      have := ih (fun i => w i.succ)
      omega
  have hd (i : ℕ) : 2 ≤ (selfDelim i).length := by simp [selfDelim]
  simp only [encodeBoolCircuit, List.length_append]
  have := prog c.program
  have := outs c.outputs
  have := hd n
  have := hd m
  have := hd c.size
  omega

/-- Count the gates, both output lists and all six delimiters.
Paper: `lem:length`.

[Final Version, Logarithmic lengths, p. 3](../../paper/PCP-for-PPAD-final.pdf#page=3) -/
theorem EOLCircuitInstance.size_bound {n : ℕ} (I : EOLCircuitInstance n) :
    3 * (I.S.size + I.P.size) + 2 * n + 12 ≤ I.N := by
  rw [N, encode, List.length_append]
  have := circuit_size_le I.S
  have := circuit_size_le I.P
  omega

end PcpForPpad
