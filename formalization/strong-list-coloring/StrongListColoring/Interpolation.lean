module
public import StrongListColoring.Removal
public import Mathlib.Combinatorics.Nullstellensatz

/-! Interpolation on the prime field and the zero-sum representation. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {K V E : Type*} [Field K]

theorem bounded_sum {d : V → ℕ} (s : Finset E) (f : E → MvPolynomial V K)
    (h : ∀ i ∈ s, Bounded d (f i)) : Bounded d (∑ i ∈ s, f i) :=
  fun i => (degreeOf_sum_le ..).trans (Finset.sup_le fun j hj => h j hj i)

theorem deg_subst (f : MvPolynomial V K) (g : V → MvPolynomial V K)
    (i : V) (n : ℕ) (h : ∀ m ∈ f.support, ∑ j ∈ m.support, m j * (g j).degreeOf i ≤ n) :
    (aeval g f).degreeOf i ≤ n := by
  rw [f.as_sum, map_sum]
  apply (degreeOf_sum_le ..).trans
  refine Finset.sup_le fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod]
  exact (degreeOf_C_mul_le ..).trans ((degreeOf_prod_le ..).trans
    ((sum_le_sum fun _ _ => degreeOf_pow_le ..).trans (h m hm)))

theorem deg_subst_diag (f : MvPolynomial V K) (g : V → MvPolynomial V K)
    (i : V) (h : ∀ j, i ≠ j → (g j).degreeOf i = 0) :
    (aeval g f).degreeOf i ≤ f.degreeOf i * (g i).degreeOf i := by
  apply deg_subst
  intro m hm
  rw [sum_eq_single i (fun j _ hj => by rw [h _ hj.symm, mul_zero])
    (fun hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_mul])]
  exact Nat.mul_le_mul_right _ (monomial_le_degreeOf i hm)

theorem Bounded.shift {d : V → ℕ} {f : MvPolynomial V K} (h : Bounded d f) (c : K) :
    Bounded d (StrongListColoring.shift c f) := by
  intro i
  apply (deg_subst_diag f (fun j => X j + C c) i ?_).trans
  · have hi : ((X i + C c : MvPolynomial V K).degreeOf i) ≤ 1 :=
      (degreeOf_add_le ..).trans (by simp)
    exact (Nat.mul_le_mul (h i) hi).trans (by simp)
  · intro j hij
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by simp [degreeOf_X_of_ne hij]))

theorem eval_subst (x : V → K) (f : MvPolynomial V K) (g : V → MvPolynomial V K) :
    eval x (aeval g f) = eval (fun j => eval x (g j)) f := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h h' => simp [h,h']
  | mul_X _ _ h => simp [h]

theorem eval_shift (x : V → K) (c : K) (f : MvPolynomial V K) :
    eval x (shift c f) = eval (fun j => x j + c) f := by simp [shift, eval_subst]

def plug (u v : V) (a b : K) :=
  aeval (R := K) (fun i : V => if i = u then C a else if i = v then C b else X i :
    V → MvPolynomial V K)

def put (x : V → K) (u v : V) (a b : K) :=
  fun i => if i = u then a else if i = v then b else x i

theorem eval_plug (x : V → K) (u v : V) (a b : K) (f : MvPolynomial V K) :
    eval x (plug u v a b f) = eval (put x u v a b) f := by
  rw [plug, eval_subst]
  congr 2
  funext i
  simp [put, apply_ite (eval x)]

theorem deg_plug (u v i : V) (a b : K) (f : MvPolynomial V K) :
    (plug u v a b f).degreeOf i ≤ if i = u ∨ i = v then 0 else f.degreeOf i := by
  unfold plug
  apply (deg_subst_diag _ _ _ ?_).trans
  · split_ifs <;> simp_all
  · intro j hij
    split <;> [simp; split <;> simp [degreeOf_X_of_ne hij]]

variable {p : ℕ} [Fact p.Prime]

def deltaDiff (i : V) (a b : ZMod p) :=
  (X i - C a : MvPolynomial V (ZMod p)) ^ (p-1) - (X i - C b) ^ (p-1)

theorem deg_delta (i j : V) (a b : ZMod p) :
    (deltaDiff i a b).degreeOf j ≤ if j = i then p-2 else 0 := by
  have ht (r : ZMod p) : (X i - C r : MvPolynomial V (ZMod p)).degreeOf j ≤
      if j = i then 1 else 0 := (degreeOf_sub_le ..).trans (by simp [degreeOf_X])
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, deltaDiff]
    have aux (n : ℕ) :
        ((X i - C a : MvPolynomial V (ZMod p)) ^ (n+1) - (X i - C b) ^ (n+1)).degreeOf i ≤ n := by
      induction n with
      | zero => simp; rw [← map_sub, degreeOf_C]
      | succ n ih =>
        rw [show (X i - C a : MvPolynomial V (ZMod p)) ^ (n+1+1) - (X i - C b) ^ (n+1+1) =
            (X i - C a) * ((X i - C a) ^ (n+1) - (X i - C b) ^ (n+1)) +
              C (b-a) * (X i - C b) ^ (n+1) by rw [map_sub]; ring]
        apply (degreeOf_add_le ..).trans
        apply max_le
        · exact (degreeOf_mul_le ..).trans ((add_le_add (ht a) ih).trans (by simp [add_comm]))
        · exact (degreeOf_C_mul_le ..).trans ((degreeOf_pow_le ..).trans
            ((Nat.mul_le_mul_left _ (ht b)).trans (by simp)))
    have hp := (Fact.out : p.Prime).two_le
    simpa only [show p-2+1 = p-1 by omega] using aux (p-2)
  · rw [ite_eq_right h, deltaDiff]
    apply (degreeOf_sub_le ..).trans
    apply max_le
    · exact (degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ (ht a)).trans (by simp [h]))
    · exact (degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ (ht b)).trans (by simp [h]))

def indicator (x a : ZMod p) : ZMod p := if x = a then 1 else 0

theorem eval_delta (x : V → ZMod p) (i : V) (a b : ZMod p) :
    eval x (deltaDiff i a b) = indicator (x i) b - indicator (x i) a := by
  simp only [deltaDiff, map_sub, map_pow, eval_X, eval_C, ZMod.pow_card_sub_one,
    sub_ne_zero, indicator]
  split_ifs <;> simp_all

variable [Fintype V]

theorem field_ext {d : V → ℕ} (hd : ∀ i, d i < p) {f g : MvPolynomial V (ZMod p)}
    (hf : Bounded d f) (hg : Bounded d g) (h : ∀ x : V → ZMod p, eval x f = eval x g) : f = g := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => univ)
  · intro i
    simpa [ZMod.card] using ((hf.sub hg) i).trans_lt (hd i)
  · intro x _
    rw [map_sub, h, sub_self]

theorem marginal_zero (f : MvPolynomial V (ZMod p)) (i : V) (hf : f.degreeOf i ≤ p-2)
    (x : ZMod p → V → ZMod p) (hi : ∀ a, x a i = a)
    (hx : ∀ a j, j ≠ i → x a j = x 0 j) : ∑ a, eval (x a) f = 0 := by
  simp_rw [eval_eq']
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  let c := ∏ j ∈ univ.erase i, x 0 j ^ m j
  have he (a : ZMod p) : (∏ j, x a j ^ m j) = a ^ m i * c := by
    rw [← mul_prod_erase _ _ (mem_univ i), hi]
    exact congrArg _ (prod_congr rfl fun j hj => by rw [hx a j (mem_erase.mp hj).1])
  have hl := (monomial_le_degreeOf i hm).trans hf
  have hp := (Fact.out : p.Prime).two_le
  simp_rw [he, ← mul_sum, ← sum_mul]
  rw [FiniteField.sum_pow_lt_card_sub_one (ZMod p) _ (by rw [ZMod.card]; omega), zero_mul, mul_zero]

end StrongListColoring
