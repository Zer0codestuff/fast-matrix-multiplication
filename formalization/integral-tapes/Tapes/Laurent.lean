module
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.Ring

/-! A signed Laurent certificate is checked as an equality of multisets of
coordinate words, retaining multiplicities. Every coefficient is integral. -/
@[expose] public section
namespace Tapes.Laurent

structure Atom where
  label : ℕ
  degree : ℤ
  neg : Bool
  deriving DecidableEq

abbrev Form := List Atom
abbrev Term := Form × Form × Form
abbrev Tape := List Term

structure Key where
  a : ℕ
  b : ℕ
  c : ℕ
  degree : ℤ
  deriving DecidableEq

abbrev Word := Key × Bool

def triple (a b c : Atom) : Word :=
  (⟨a.label,b.label,c.label,a.degree+b.degree+c.degree⟩,a.neg ^^ b.neg ^^ c.neg)

def expand (t : Term) : List Word :=
  t.1.flatMap fun a => t.2.1.flatMap fun b => t.2.2.map fun c => triple a b c

def words (T : Tape) := T.flatMap expand

def slot (i k j : ℕ) : Key := ⟨10*i+k,10*k+j,10*i+j,0⟩

def target (n : ℕ) (mask : Bool) : List Key :=
  (List.range n).flatMap fun t =>
    let k := t+1
    (if mask && t == 0 then [] else [slot 1 k 1,slot 1 k 2]) ++ [slot 2 k 1,slot 2 k 2]

def part (w : List Word) (sign : Bool) :=
  (w.filter fun t => t.2 == sign && decide (t.1.degree ≤ 0)).map Prod.fst

-- The sorting key only affects performance. The equality compares all four fields.
def order (w : Key) := ((w.a*100+w.b)*100+w.c)*10+w.degree.natAbs

def put (x : Key) : List Key → List Key
  | [] => [x]
  | y :: ys => if order x ≤ order y then x :: y :: ys else y :: put x ys

theorem putPerm (x : Key) (u : List Key) : (put x u).Perm (x :: u) := by
  induction u with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [put]
    split
    · exact List.Perm.refl _
    exact (ih.cons y).trans (List.Perm.swap _ _ _)

def sorted (u : List Key) := u.foldr put []

theorem sortPerm (u : List Key) : (sorted u).Perm u := by
  induction u with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (putPerm x (sorted xs)).trans (ih.cons x)

def check (T : Tape) (n : ℕ) (mask : Bool) :=
  sorted (part (words T) false) == sorted (part (words T) true ++ target n mask)

def inBox (r c : ℕ) (a : Atom) : Bool :=
  decide (1 ≤ a.label / 10 ∧ a.label / 10 ≤ r ∧ 1 ≤ a.label % 10 ∧ a.label % 10 ≤ c)

def valid (T : Tape) (n : ℕ) (mask : Bool) : Bool :=
  (T.length == if mask then 3*n-1 else 3*n+1) &&
  T.all (fun t => t.1.all (fun a => inBox 2 n a && !(mask && a.label == 11)) &&
    t.2.1.all (inBox n 2) && t.2.2.all (inBox 2 2)) &&
  (words T).all (fun w => decide (-4 ≤ w.1.degree)) && check T n mask

theorem balance {T : Tape} {n : ℕ} {mask : Bool} (h : valid T n mask = true) :
    (part (words T) false).Perm (part (words T) true ++ target n mask) := by
  have E := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  exact (sortPerm _).symm.trans (E.symm ▸ sortPerm _)

end Tapes.Laurent
