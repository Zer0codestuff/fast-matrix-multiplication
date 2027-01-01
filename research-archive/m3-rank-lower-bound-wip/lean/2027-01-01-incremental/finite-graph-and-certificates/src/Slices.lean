import LowBase
import Extra333
namespace M3Graph

def suffixBits (s : Counts) : Nat := s.b*s.c+s.c*s.a
def sliceInput (s : Counts) (ab k : Nat) : Nat :=
  let n := suffixBits s
  if k < n then inputWord n k
  else if ab.testBit (k-n) then BExp.full (2^n) else 0

theorem sliceInput_bit (s : Counts) (ab i k : Nat) (hi : i<2^(suffixBits s)) :
    (sliceInput s ab k).testBit i = (2^(suffixBits s)*ab+i).testBit k := by
  rw [Nat.testBit_two_pow_mul_add ab hi]
  unfold sliceInput
  by_cases hk : k < suffixBits s
  · simp [hk,inputWord_in _ _ _ hi]
  · simp only [hk,ite_false]
    cases ht : ab.testBit (k-suffixBits s) <;> simp [BExp.full,ht,hi]

def lowKey (s : Counts) (k : Nat) : Bool :=
  Signal.lowAccept Ops.bool s (edgeVal Ops.bool s k.testBit)
def key333 (s : Counts) (k : Nat) : Bool :=
  Signal.accept333 Ops.bool s (edgeVal Ops.bool s k.testBit)
def sliceLow (s : Counts) (ab : Nat) : Nat :=
  let o := Ops.packed (2^suffixBits s)
  Signal.lowAccept o s (edgeVal o s (sliceInput s ab))
def slice333 (s : Counts) (ab : Nat) : Nat :=
  let o := Ops.packed (2^suffixBits s)
  Signal.accept333 o s (edgeVal o s (sliceInput s ab))
def sliceHigh (s : Counts) (ab : Nat) : Nat :=
  let o := Ops.packed (2^suffixBits s)
  Signal.accept o s (edgeVal o s (sliceInput s ab))

private theorem edge_slice_bit (s : Counts) (ab i : Nat) (hi : i<2^(suffixBits s)) :
    (fun a j b k => (edgeVal (Ops.packed (2^suffixBits s)) s (sliceInput s ab) a j b k).testBit i) =
      edgeVal Ops.bool s ((2^suffixBits s * ab+i).testBit) := by
  funext a j b k
  unfold edgeVal
  cases edgeIndex s a j b k <;> simp [Ops.packed,Ops.bool,sliceInput_bit _ _ _ _ hi]

theorem sliceLow_bit (s : Counts) (ab i : Nat) (hi : i<2^(suffixBits s)) :
    (sliceLow s ab).testBit i = lowKey s (2^suffixBits s*ab+i) := by
  unfold sliceLow lowKey
  rw [Signal.map_lowAccept _ _ _ (Ops.packedHom _ _ hi),edge_slice_bit s ab i hi]
theorem slice333_bit (s : Counts) (ab i : Nat) (hi : i<2^(suffixBits s)) :
    (slice333 s ab).testBit i = key333 s (2^suffixBits s*ab+i) := by
  unfold slice333 key333
  rw [Signal.map_accept333 _ _ _ (Ops.packedHom _ _ hi),edge_slice_bit s ab i hi]
theorem sliceHigh_bit (s : Counts) (ab i : Nat) (hi : i<2^(suffixBits s)) :
    (sliceHigh s ab).testBit i = acceptKey s (2^suffixBits s*ab+i) := by
  unfold sliceHigh acceptKey
  rw [Signal.map_accept (Ops.packedHom _ _ hi),edge_slice_bit s ab i hi]

def sliceKeys (s : Counts) (ab : Nat) (ks : List Nat) : List Nat :=
  let n := 2^suffixBits s
  (ks.filter fun k => k/n == ab).map (· % n)

theorem sliceKeys_mem (s : Counts) (ab i : Nat) (ks : List Nat)
    (h : i ∈ sliceKeys s ab ks) :
    2^suffixBits s*ab+i ∈ ks := by
  rcases List.mem_map.mp h with ⟨k,hk,he⟩
  have hk' := List.mem_filter.mp hk
  have hdiv : k / 2^suffixBits s = ab := by simpa using hk'.2
  have hm := Nat.div_add_mod k (2^suffixBits s)
  rw [hdiv,he] at hm
  simpa [hm] using hk'.1

theorem key_split (s : Counts) (g : Graph) (hb : g.bounded s = true) :
    ∃ i < 2^suffixBits s, g.key s = 2^suffixBits s*g.ab+i := by
  have h : g.ab < 2^(s.a*s.b) ∧ g.bc<2^(s.b*s.c) ∧ g.ca<2^(s.c*s.a) := of_decide_eq_true hb
  refine ⟨g.bc*2^(s.c*s.a)+g.ca,?_,?_⟩
  · unfold suffixBits
    rw [Nat.pow_add]
    have hh := Nat.mul_le_mul_right (2^(s.c*s.a)) (show g.bc+1≤2^(s.b*s.c) by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega
  · unfold Graph.key suffixBits
    rw [Nat.mul_comm (2^(s.b*s.c+s.c*s.a)) g.ab]
    omega

theorem slice_cover {s : Counts} {ab : Nat} {word : Nat} {p : Nat → Bool}
    (hb : ∀ i < 2^suffixBits s, word.testBit i = p (2^suffixBits s*ab+i))
    (ks : List Nat)
    (hc : word &&& (BExp.full (2^suffixBits s) ^^^ keyMask (sliceKeys s ab ks)) = 0)
    (g : Graph) (hbound : g.bounded s = true) (hab : g.ab = ab)
    (hp : p (g.key s) = true) : g.key s ∈ ks := by
  obtain ⟨i,hi,he⟩ := key_split s g hbound
  rw [hab] at he
  have h := congrArg (fun n : Nat => n.testBit i) hc
  have hp' : p (2^suffixBits s*ab+i) = true := by simpa [← he] using hp
  simp [hb i hi,BExp.full,hi,keyMask_bit,hp'] at h
  rw [he]
  exact sliceKeys_mem _ _ _ _ h

end M3Graph
