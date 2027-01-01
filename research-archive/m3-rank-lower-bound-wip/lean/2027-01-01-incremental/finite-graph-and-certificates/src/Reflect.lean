import SignalHom
namespace M3Graph
def bits (s : Counts) : Nat := s.a*s.b + s.b*s.c + s.c*s.a

def edgeIndex (s : Counts) (a i b j : Nat) : Option Nat :=
  if a = 0 ∧ b = 1 then some (s.b*s.c+s.c*s.a+i*s.b+j)
  else if a = 1 ∧ b = 0 then some (s.b*s.c+s.c*s.a+j*s.b+i)
  else if a = 1 ∧ b = 2 then some (s.c*s.a+i*s.c+j)
  else if a = 2 ∧ b = 1 then some (s.c*s.a+j*s.c+i)
  else if a = 2 ∧ b = 0 then some (i*s.a+j)
  else if a = 0 ∧ b = 2 then some (j*s.a+i)
  else none

def edgeVal (o : Ops α) (s : Counts) (v : Nat → α) : EdgeVal α :=
  fun a i b j => ((edgeIndex s a i b j).map v).getD o.ff

def acceptKey (s : Counts) (k : Nat) : Bool :=
  Signal.accept Ops.bool s (edgeVal Ops.bool s k.testBit)
def acceptWord (s : Counts) : Nat :=
  let n := bits s
  Signal.accept (Ops.packed (2^n)) s (edgeVal (Ops.packed (2^n)) s (inputWord n))

theorem acceptWord_bit (s : Counts) (k : Nat) (hk : k < 2^(bits s)) :
    (acceptWord s).testBit k = acceptKey s k := by
  unfold acceptWord acceptKey
  rw [Signal.map_accept (Ops.packedHom (2^bits s) k hk)]
  congr 1
  funext a i b j
  unfold edgeVal
  cases edgeIndex s a i b j <;> simp [Ops.packed,Ops.bool,inputWord_in _ _ _ hk]

def keyMask : List Nat → Nat
  | [] => 0
  | k::ks => (2^k) ||| keyMask ks

theorem keyMask_bit (ks : List Nat) (k : Nat) :
    (keyMask ks).testBit k = decide (k ∈ ks) := by
  induction ks with
  | nil => simp [keyMask]
  | cons i is ih =>
    simp [keyMask, Nat.testBit_two_pow, ih,eq_comm]

theorem certified_cover (s : Counts) (ks : List Nat)
    (h : acceptWord s &&& (BExp.full (2^bits s) ^^^ keyMask ks) = 0)
    (k : Nat) (hk : k < 2^bits s) (ha : acceptKey s k = true) : k ∈ ks := by
  have hh := congrArg (fun n : Nat => n.testBit k) h
  simp [acceptWord_bit s k hk,keyMask_bit,BExp.full,hk,ha] at hh
  exact hh

end M3Graph
