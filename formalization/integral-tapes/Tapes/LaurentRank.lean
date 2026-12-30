module
public import Tapes.Border
public import Mathlib.Algebra.Polynomial.Laurent

/-! Laurent polynomial rank over the original field with no bound on pole order or coefficient size. -/
@[expose] public section
noncomputable section
namespace Tapes.Laurent
open Polynomial
variable {K L A B D : Type} [Field K] [Field L] {r n : ℕ} {m : Bool}

abbrev LaurentTerm (K A B D : Type) [Field K] :=
  (A → LaurentPolynomial K) × (B → LaurentPolynomial K) × (D → LaurentPolynomial K)

def termValue (i : A × B × D) (v : LaurentTerm K A B D) :=
  v.1 i.1 * v.2.1 i.2.1 * v.2.2 i.2.2

/-- Equality in the Laurent polynomial ring with an ordinary polynomial
is precisely the cancellation of all negative powers. -/
def laurentLE (r : ℕ) (u : A × B × D → K) :=
  ∃ (l : List (LaurentTerm K A B D)) (f : A × B × D → K[X]), l.length ≤ r ∧
    ∀ i, (f i).eval 0 = u i ∧ (f i).toLaurent = (l.map (termValue i)).sum

theorem laurentLE.baseChange [Infinite L] {u : A × B × D → K} (h : laurentLE r u)
    (j : K →+* L) : borderLE r (j ∘ u) := by
  obtain ⟨l,f,hl,hf⟩ := h
  have E : j ∘ u = fun i => eval 0 ((f i).map j) := by
    funext i
    rw [eval_zero_map,(hf i).1]
    rfl
  rw [E]
  apply polynomialClosure r (fun i => (f i).map j)
  intro t ht
  let g := LaurentPolynomial.eval₂ j (Units.mk0 t ht)
  let a (v : LaurentTerm K A B D) := (g ∘ v.1,g ∘ v.2.1,g ∘ v.2.2)
  refine ⟨l.map a,by rw [List.length_map]; exact hl,fun i => ?_⟩
  have e := congrArg g (hf i).2
  rw [← List.sum_map_hom] at e
  simp only [g,LaurentPolynomial.eval₂_toLaurent,Units.val_mk0,Function.comp_def,termValue,map_mul] at e
  simp only [List.map_map,eval_map]
  exact e

def symbol (x : ℕ → K) (a : Atom) :=
  sign a.neg (LaurentPolynomial.C (x a.label) * LaurentPolynomial.T a.degree)

def series (x : ℕ → K) (p : Form) := (p.map (symbol x)).sum

def weight (x y z : ℕ → K) (w : Key) :=
  LaurentPolynomial.C (mon x y z w) * LaurentPolynomial.T w.degree

theorem triple_series (x y z : ℕ → K) (a b c : Atom) :
    sign (triple a b c).2 (weight x y z (triple a b c).1) =
      symbol x a * symbol y b * symbol z c := by
  cases h : a.neg <;> cases k : b.neg <;> cases l : c.neg <;>
    simp only [weight,sign,symbol,triple,mon,h,k,l,map_mul,LaurentPolynomial.T_add] <;>
    simp only [Bool.xor_true,Bool.xor_false,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false] <;> ring

theorem series_identity {T : Tape} (h : valid T n m = true) (x y z : ℕ → K) :
    (curve T n m x y z).toLaurent =
      (T.map fun p => series x p.1 * series y p.2.1 * series z p.2.2).sum := by
  have E : LaurentPolynomial.C (matrix n m x y z) = ((target n m).map (weight x y z)).sum := by
    rw [matrix,← List.sum_map_hom]
    congr 1
    apply List.map_congr_left
    intro w hw
    simp [weight,targetDegree n m w hw]
  have F := distribute T (fun w => sign w.2 (weight x y z w.1)) (symbol x) (symbol y)
    (symbol z) (triple_series x y z)
  unfold curve series
  rw [map_add,toLaurent_C,E,← throughZero h,← F,← List.sum_map_hom,← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_apply,tailPoly]
  split
  · simp
  next hd =>
    rw [zero_add,toLaurent_C_mul_X_pow,Int.toNat_of_nonneg (by omega)]
    simp [sign,weight,ite_mul,apply_ite LaurentPolynomial.C]

theorem tapeLaurent {T : Tape} (h : valid T n m = true)
    (x : A → ℕ → K) (y : B → ℕ → K) (z : D → ℕ → K) :
    laurentLE (if m then 3*n-1 else 3*n+1)
      (fun i : A × B × D => matrix n m (x i.1) (y i.2.1) (z i.2.2)) := by
  let a (p : Term) : LaurentTerm K A B D := (fun i => series (x i) p.1,
    fun j => series (y j) p.2.1,fun k => series (z k) p.2.2)
  refine ⟨T.map a,fun i => curve T n m (x i.1) (y i.2.1) (z i.2.2),?_,
    fun i => ⟨atZero _ _ _ _ _ _,?_⟩⟩
  · rw [List.length_map]
    exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).le
  rw [List.map_map]
  exact series_identity h _ _ _

end Tapes.Laurent
