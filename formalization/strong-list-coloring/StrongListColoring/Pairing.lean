module
public import StrongListColoring.Weights

/-! The factorial pairing on arbitrary binary-form slots and the two adjoints. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {K V : Type*} [Field K]

def raw (K : Type*) [Field K] (d i j : ℕ) : K :=
  if i+j = d then (-1 : K)^i * i.factorial * j.factorial else 0

def binary (K : Type*) [Field K] (d i j : ℕ) : K := raw K d i j / d.factorial

theorem binary_eq (d i j : ℕ) :
    binary K d i j = if i+j = d then weight K d i else 0 := by
  by_cases h : i+j = d
  · subst d; simp [binary,raw,weight]
  · simp [binary,raw,h]

theorem raw_swap (d i j : ℕ) : raw K d i j = (-1 : K)^d * raw K d j i := by
  by_cases h : i+j = d
  · subst d
    have hs : (-1 : K)^j * (-1)^j = 1 := by rw [← mul_pow]; simp
    rw [raw, raw, ite_eq_left rfl, ite_eq_left (add_comm _ _), pow_add]
    linear_combination -((-1 : K)^i * i.factorial * j.factorial) * hs
  · simp [raw,h,show j+i ≠ d by omega]

theorem raw_x (d i j : ℕ) :
    raw K (d+1) (1+i) j = -(↑(d+1 : ℕ) - (j : K)) * raw K d i j := by
  by_cases h : i+j = d
  · subst d
    rw [raw, raw, ite_eq_left (by omega), ite_eq_left rfl, add_comm 1 i, pow_succ,
      Nat.factorial_succ]
    push_cast
    ring
  · simp [raw,h,show 1+i+j ≠ d+1 by omega]

theorem raw_y (d i j : ℕ) (hi : i ≤ d) :
    raw K (d+1) i j = (j : K) * raw K d i (j-1) := by
  cases j with
  | zero =>
    simp [raw,show i ≠ d+1 by omega]
  | succ j =>
    simp only [raw, Nat.succ_sub_one, ← add_assoc, Nat.add_right_cancel_iff]
    split <;> simp [Nat.factorial_succ]; ring

variable [Fintype V]

def kernel (K : Type*) [Field K] (d : V → ℕ) (i j : V →₀ ℕ) : K :=
  ∏ x, raw K (d x) (i x) (j x)

def contract (d : V → ℕ) (f g : MvPolynomial V K) : K :=
  f.coeff.sum fun i a => g.coeff.sum fun j b => a * b * kernel K d i j

def normFactor (K : Type*) [Field K] (d : V → ℕ) : K := ∏ x, ((d x).factorial : K)

def pairing (d : V → ℕ) (f g : MvPolynomial V K) : K :=
  contract d f g / normFactor K d

theorem contract_mono (d : V → ℕ) (i j : V →₀ ℕ) (a b : K) :
    contract d (monomial i a) (monomial j b) = a * b * kernel K d i j := by
  change (Finsupp.single i a).sum (fun x c => (Finsupp.single j b).sum
    fun y r => c * r * kernel K d x y) = _
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp [Finsupp.sum]

theorem pairing_mono (d : V → ℕ) (i j : V →₀ ℕ) (a b : K) :
    pairing d (monomial i a) (monomial j b) =
      a * b * ∏ x, binary K (d x) (i x) (j x) := by
  rw [pairing, contract_mono, kernel, normFactor]
  simp only [binary, prod_div_distrib, mul_div_assoc]

theorem contract_add_left (d : V → ℕ) (f g h : MvPolynomial V K) :
    contract d (f+g) h = contract d f h + contract d g h := by
  unfold contract
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index'
  · simp [Finsupp.sum]
  · simp [Finsupp.sum,add_mul,sum_add_distrib]

theorem contract_add (d : V → ℕ) (f g h : MvPolynomial V K) :
    contract d f (g+h) = contract d f g + contract d f h := by
  induction f using MvPolynomial.induction_on' with
  | add f f' hf hf' => simp only [contract_add_left, hf, hf']; ring
  | monomial i a =>
    have he (q : MvPolynomial V K) :
        contract d (monomial i a) q = q.coeff.sum fun j b => a * b * kernel K d i j := by
      unfold contract
      change (Finsupp.single i a).sum _ = _
      rw [Finsupp.sum_single_index]
      simp [Finsupp.sum]
    simp only [he, AddMonoidAlgebra.coeff_add]
    apply Finsupp.sum_add_index' <;> simp [mul_add,add_mul]

theorem contract_zero (d : V → ℕ) (f : MvPolynomial V K) : contract d f 0 = 0 := by
  simp [contract,Finsupp.sum]

theorem contract_sub (d : V → ℕ) (f g h : MvPolynomial V K) :
    contract d f (g-h) = contract d f g - contract d f h := by
  rw [eq_sub_iff_add_eq, ← contract_add, sub_add_cancel]

theorem contract_sub_left (d : V → ℕ) (f g h : MvPolynomial V K) :
    contract d (f-g) h = contract d f h - contract d g h := by
  rw [eq_sub_iff_add_eq, ← contract_add_left, sub_add_cancel]

theorem contract_scale (d : V → ℕ) (f g : MvPolynomial V K) (c : K) :
    contract d f (C c * g) = c * contract d f g := by
  induction g using MvPolynomial.induction_on' with
  | add g h hg hh => rw [mul_add, contract_add, contract_add, hg, hh, mul_add]
  | monomial j b =>
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg => rw [contract_add_left, contract_add_left, hf, hg, mul_add]
    | monomial i a => rw [C_mul_monomial, contract_mono, contract_mono]; ring

theorem contract_swap (d : V → ℕ) (f g : MvPolynomial V K) :
    contract d f g = (∏ x, (-1 : K)^(d x)) * contract d g f := by
  unfold contract Finsupp.sum
  rw [mul_sum, sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have he : kernel K d i j = (∏ x, (-1 : K)^(d x)) * kernel K d j i := by
    rw [kernel, kernel, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => raw_swap ..
  simp only [he]
  ring

end StrongListColoring
