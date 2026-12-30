module
public import Tapes.Laurent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.Eval

/-! From the signed word permutation to a polynomial curve through the
matrix multiplication form. The parameter is invertible only off the origin. -/
@[expose] public section
noncomputable section
namespace Tapes.Laurent
open Polynomial
variable {K : Type} [Field K]

def sign {R : Type} [Neg R] (b : Bool) (x : R) := if b then -x else x

def mon (x y z : ℕ → K) (w : Key) := x w.a * y w.b * z w.c

def matrix (n : ℕ) (mask : Bool) (x y z : ℕ → K) :=
  ((target n mask).map (mon x y z)).sum

def linear (t : K) (x : ℕ → K) (f : Form) :=
  (f.map fun a => sign a.neg (x a.label * t^a.degree)).sum

def productAt (t : K) (x y z : ℕ → K) (p : Term) :=
  linear t x p.1 * linear t y p.2.1 * linear t z p.2.2

private theorem flatSum {α β R : Type} [AddMonoid R] (l : List α) (f : α → List β) (g : β → R) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]

private theorem tripleValue (t : K) (ht : t ≠ 0) (x y z : ℕ → K) (a b c : Atom) :
    sign (triple a b c).2 (mon x y z (triple a b c).1 * t^(triple a b c).1.degree) =
    sign a.neg (x a.label*t^a.degree) * sign b.neg (y b.label*t^b.degree) *
      sign c.neg (z c.label*t^c.degree) := by
  cases h : a.neg <;> cases k : b.neg <;> cases l : c.neg <;>
    simp [sign,triple,mon,h,k,l,zpow_add₀ ht] <;> ring

theorem distribute {R : Type} [CommRing R] (T : Tape) (f : Word → R)
    (u v w : Atom → R) (h : ∀ a b c, f (triple a b c) = u a * v b * w c) :
    ((words T).map f).sum = (T.map fun p =>
      (p.1.map u).sum * (p.2.1.map v).sum * (p.2.2.map w).sum).sum := by
  unfold words
  rw [flatSum]
  congr 1
  apply List.map_congr_left
  intro p _
  unfold expand
  simp only [flatSum,List.map_map,Function.comp_def,h]
  simp_rw [List.sum_map_mul_left,List.sum_map_mul_right]
  simp_rw [List.sum_map_mul_left,List.sum_map_mul_right]

theorem expandValue (T : Tape) (t : K) (ht : t ≠ 0) (x y z : ℕ → K) :
    ((words T).map fun w => sign w.2 (mon x y z w.1 * t^w.1.degree)).sum =
      (T.map (productAt t x y z)).sum := by
  let a := fun (v : ℕ → K) (i : Atom) => sign i.neg (v i.label * t^i.degree)
  exact distribute T _ (a x) (a y) (a z) (tripleValue t ht x y z)

private theorem parts {K : Type} [CommRing K] (w : List Word) (f : Key → K) :
    (w.map (fun v => if v.1.degree ≤ 0 then sign v.2 (f v.1) else 0)).sum =
      ((part w false).map f).sum - ((part w true).map f).sum := by
  induction w with
  | nil => simp [part]
  | cons a l ih =>
    unfold part at *
    cases h : a.2 <;> by_cases d : a.1.degree ≤ 0 <;>
      simp only [List.map_cons,List.sum_cons,ih,List.filter_cons,h,d] <;>
      simp [sign] <;> ring

theorem throughZero {K : Type} [CommRing K] {T : Tape} {n : ℕ} {m : Bool} (h : valid T n m = true)
    (f : Key → K) :
    ((words T).map (fun v => if v.1.degree ≤ 0 then sign v.2 (f v.1) else 0)).sum =
      ((target n m).map f).sum := by
  rw [parts,((balance h).map f).sum_eq,List.map_append,List.sum_append]
  ring

theorem targetDegree (n : ℕ) (m : Bool) : ∀ k ∈ target n m, k.degree = 0 := by
  intro k hk
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hk
  simp only at hi
  split at hi
  · simp [slot] at hi; rcases hi with rfl|rfl <;> rfl
  · simp [slot] at hi; rcases hi with rfl|rfl|rfl|rfl <;> rfl

def tailPoly (x y z : ℕ → K) (v : Word) : K[X] :=
  if v.1.degree ≤ 0 then 0 else C (sign v.2 (mon x y z v.1)) * X^v.1.degree.toNat

def curve (T : Tape) (n : ℕ) (m : Bool) (x y z : ℕ → K) : K[X] :=
  C (matrix n m x y z) + ((words T).map (tailPoly x y z)).sum

theorem atZero (T : Tape) (n : ℕ) (m : Bool) (x y z : ℕ → K) :
    eval 0 (curve T n m x y z) = matrix n m x y z := by
  unfold curve
  rw [eval_add,eval_C,add_eq_left]
  change evalRingHom 0 _ = _
  rw [← List.sum_map_hom]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  simp only [Function.comp_apply,coe_evalRingHom,tailPoly]
  split
  · exact eval_zero
  next h => simp [zero_pow (show w.1.degree.toNat ≠ 0 by omega)]

theorem offZero {T : Tape} {n : ℕ} {m : Bool} (h : valid T n m = true)
    (t : K) (ht : t ≠ 0) (x y z : ℕ → K) :
    eval t (curve T n m x y z) = (T.map (productAt t x y z)).sum := by
  let f := fun w : Key => mon x y z w * t^w.degree
  have E : matrix n m x y z = ((target n m).map f).sum := by
    unfold matrix
    congr 1
    apply List.map_congr_left
    intro w hw
    simp [f,targetDegree n m w hw]
  unfold curve
  rw [eval_add,eval_C,E,← throughZero h,← expandValue T t ht]
  change _ + evalRingHom t _ = _
  rw [← List.sum_map_hom,← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_apply,coe_evalRingHom,tailPoly,f]
  split
  · simp
  next d =>
    rw [eval_mul,eval_C,eval_pow,eval_X,← zpow_natCast,Int.toNat_of_nonneg (by omega)]
    simp [sign,ite_mul]

end Tapes.Laurent
