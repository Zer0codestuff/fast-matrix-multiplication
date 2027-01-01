import Graph
import Init.Data.Nat.Bitwise.Lemmas

namespace M3Graph

/-- Boolean circuit.  Evaluation as a packed natural-number truth table is
proved correct bit by bit. Constant folding is definitional. -/
inductive BExp where
  | lit : Bool → BExp
  | var : Nat → BExp
  | neg : BExp → BExp
  | conj : BExp → BExp → BExp
  | disj : BExp → BExp → BExp
  deriving Repr

namespace BExp

def btrue : BExp := .lit true
def bfalse : BExp := .lit false
def bnot : BExp → BExp
  | .lit b => .lit (!b)
  | .neg x => x
  | x => .neg x
def band : BExp → BExp → BExp
  | .lit false, _ => bfalse
  | _, .lit false => bfalse
  | .lit true, x => x
  | x, .lit true => x
  | x,y => .conj x y
def bor : BExp → BExp → BExp
  | .lit true, _ => btrue
  | _, .lit true => btrue
  | .lit false, x => x
  | x, .lit false => x
  | x,y => .disj x y

infixr:64 " &ᵦ " => band
infixr:62 " |ᵦ " => bor
prefix:70 "!ᵦ " => bnot

def eval (σ : Nat → Bool) : BExp → Bool
  | .lit b => b
  | .var i => σ i
  | .neg x => !(eval σ x)
  | .conj x y => eval σ x && eval σ y
  | .disj x y => eval σ x || eval σ y

@[simp] theorem eval_btrue (σ : Nat → Bool) : eval σ btrue = true := rfl
@[simp] theorem eval_bfalse (σ : Nat → Bool) : eval σ bfalse = false := rfl
@[simp] theorem eval_bnot (σ : Nat → Bool) (x : BExp) :
    eval σ (bnot x) = !(eval σ x) := by
  cases x <;> simp [bnot, eval]
@[simp] theorem eval_band (σ : Nat → Bool) (x y : BExp) :
    eval σ (band x y) = (eval σ x && eval σ y) := by
  cases x <;> cases y <;> simp [band, btrue, bfalse, eval] <;>
    split <;> simp_all <;> rfl
@[simp] theorem eval_bor (σ : Nat → Bool) (x y : BExp) :
    eval σ (bor x y) = (eval σ x || eval σ y) := by
  cases x <;> cases y <;> simp [bor, btrue, bfalse, eval] <;>
    split <;> simp_all <;> rfl

def all : List BExp → BExp
  | [] => btrue
  | x::xs => band x (all xs)
def any : List BExp → BExp
  | [] => bfalse
  | x::xs => bor x (any xs)
@[simp] theorem eval_all (σ : Nat → Bool) (xs : List BExp) :
    eval σ (all xs) = xs.all (eval σ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [all, ih]
@[simp] theorem eval_any (σ : Nat → Bool) (xs : List BExp) :
    eval σ (any xs) = xs.any (eval σ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [any, ih]

def eqb (x y : BExp) : BExp := (x &ᵦ y) |ᵦ (!ᵦ x &ᵦ !ᵦ y)

/-- Unary threshold count implemented as a dynamic programming list.
Index k stores the predicate that at least k inputs are true. -/
def countStep (row : List BExp) (x : BExp) : List BExp :=
  btrue :: (List.zipWith (fun old lower => old |ᵦ (x &ᵦ lower)) row.tail row)
def countRow (n : Nat) (xs : List BExp) : List BExp :=
  xs.foldl countStep (btrue :: List.replicate n bfalse)
def atLeast (n : Nat) (xs : List BExp) : BExp :=
  ((countRow n xs)[n]?).getD bfalse
def atMost (n : Nat) (xs : List BExp) : BExp := bnot (atLeast (n+1) xs)
def exactly (n : Nat) (xs : List BExp) : BExp := atLeast n xs &ᵦ atMost n xs

/-- Full bit mask for N assignments. -/
def full (N : Nat) : Nat := 2^N-1

def word (N : Nat) (vs : Nat → Nat) : BExp → Nat
  | .lit true => full N
  | .lit false => 0
  | .var i => vs i
  | .neg x => full N ^^^ word N vs x
  | .conj x y => word N vs x &&& word N vs y
  | .disj x y => word N vs x ||| word N vs y

theorem word_bit (N : Nat) (vs : Nat → Nat) (i : Nat) (hi : i < N) (e : BExp) :
    (word N vs e).testBit i = eval (fun j => (vs j).testBit i) e := by
  induction e with
  | lit b => cases b <;> simp [word, eval, full, hi]
  | var j => rfl
  | neg x ih => simp [word, eval, full, hi, ih]
  | conj x y ihx ihy => simp [word, eval, ihx, ihy]
  | disj x y ihx ihy => simp [word, eval, ihx, ihy]

/-- Efficient periodic bits: each iteration duplicates a 2^k-bit block. -/
def repeatBlock (start : Nat) (width : Nat) : Nat → Nat
  | 0 => start
  | n+1 =>
     let z := repeatBlock start width n
     z ||| (z <<< (width * 2^n))
def varWord (n k : Nat) : Nat :=
  if k < n then
    repeatBlock ((full (2^k)) <<< (2^k)) (2^(k+1)) (n-k-1)
  else 0

end BExp

end M3Graph

