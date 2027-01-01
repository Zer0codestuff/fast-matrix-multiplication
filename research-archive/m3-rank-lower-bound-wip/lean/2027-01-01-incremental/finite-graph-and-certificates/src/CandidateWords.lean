import OrbitCover
namespace M3Graph

def packBools : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat ||| (packBools bs <<< 1)

theorem packed_bools_bit (bs : List Bool) (i : Nat) :
    (packBools bs).testBit i = (bs[i]?).getD false := by
  induction bs generalizing i with
  | nil => simp [packBools]
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [packBools]
    | succ i =>
      have hh : b.toNat < 2^(i+1) := by
        cases b <;> simp [Nat.pow_succ,Nat.two_pow_pos] <;> have hp := Nat.two_pow_pos i <;> omega
      simp [packBools,Nat.testBit_lt_two_pow hh,ih]

def candidateInput (ks : List Nat) (k : Nat) : Nat :=
  packBools (ks.map (fun i => i.testBit k))

def candidateWord (s : Counts) (ks : List Nat) : Nat :=
  Signal.accept (Ops.packed ks.length) s
    (edgeVal (Ops.packed ks.length) s (candidateInput ks))

theorem candidateWord_bit (s : Counts) (ks : List Nat) (i : Nat) (hi : i < ks.length) :
    (candidateWord s ks).testBit i = acceptKey s ks[i] := by
  unfold candidateWord acceptKey
  rw [Signal.map_accept (Ops.packedHom ks.length i hi)]
  congr 1
  funext a k b j
  unfold edgeVal
  cases edgeIndex s a k b j <;>
    simp [Ops.packed,Ops.bool,candidateInput,packed_bools_bit,List.getElem?_eq_getElem hi]

def keepWord (ks : List Nat) (p : Nat → Bool) : Nat :=
  packBools (ks.map p)
theorem keepWord_bit (ks : List Nat) (p : Nat → Bool) (i : Nat) (hi : i < ks.length) :
    (keepWord ks p).testBit i = p ks[i] := by
  simp [keepWord,packed_bools_bit,List.getElem?_eq_getElem hi]

theorem candidate_cover (s : Counts) (ks : List Nat) (p : Nat → Bool)
    (hc : candidateWord s ks &&& keepWord ks (fun k => !(p k)) = 0) :
    ∀ k ∈ ks, acceptKey s k = true → p k = true := by
  intro k hk ha
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hk
  have hh := congrArg (fun n : Nat => n.testBit i) hc
  simp [candidateWord_bit s ks i hi,keepWord_bit ks _ i hi,he,ha] at hh
  exact hh

end M3Graph
