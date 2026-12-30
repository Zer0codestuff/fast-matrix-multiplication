module
public import StrongListColoring.Alternation
public import Mathlib.NumberTheory.Wilson
public import Mathlib.Data.ZMod.Factorial

/-! The binary-form weights and a finite-difference proof of the beta identity. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open Finset
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

def weight (K : Type*) [Field K] (d i : ℕ) : K :=
  (-1 : K) ^ i * i.factorial * (d-i).factorial / d.factorial

theorem weight_choose {i d : ℕ} (hi : i ≤ d) (hd : d < p) :
    weight (ZMod p) d i = (-1 : ZMod p) ^ i / (d.choose i : ZMod p) := by
  have he : (d.choose i : ZMod p) * i.factorial * (d-i).factorial = d.factorial := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hi]
  have hn := factorial_ne_zero d hd
  have hc := left_ne_zero_of_mul (left_ne_zero_of_mul (he ▸ hn :
    (d.choose i : ZMod p) * i.factorial * (d-i).factorial ≠ 0))
  rw [weight, div_eq_div_iff hn hc, ← he]
  ring

def betaSum (K : Type*) [Field K] (k i : ℕ) : K :=
  ∑ r ∈ range (k+1), (-1 : K) ^ (k-r) * (k.choose r : K) / (i+r+1 : K)

theorem beta_step (k i : ℕ) :
    betaSum K (k+1) i = betaSum K k (i+1) - betaSum K k i := by
  unfold betaSum
  rw [sum_range_succ' _ (k+1)]
  have he (r : ℕ) (hr : r ∈ range (k+1)) :
      (-1 : K) ^ (k+1-(r+1)) * ((k+1).choose (r+1) : K) / (i+(↑(r+1 : ℕ))+1 : K) =
      (-1 : K) ^ (k-r) * (k.choose r : K) / (↑(i+1 : ℕ)+r+1 : K) -
      (-1 : K) ^ (k-(r+1)) * (k.choose (r+1) : K) / (i+↑(r+1 : ℕ)+1 : K) := by
    rw [Nat.choose_succ_succ', Nat.add_sub_add_right, Nat.cast_add, Nat.cast_add,
      Nat.cast_add, Nat.cast_one, show (i : K) + (r + 1) = i + 1 + r by ring]
    by_cases h : r = k
    · subst r; simp
    rw [show k-r = k-(r+1)+1 by simp at hr; omega, pow_succ]
    ring
  rw [sum_congr rfl he, sum_sub_distrib]
  conv_rhs =>
    rhs
    rw [show k+1 = k.succ by rfl, sum_range_succ']
  rw [sum_range_succ (fun r => (-1 : K) ^ (k-(r+1)) * (k.choose (r+1) : K) /
    (i+↑(r+1 : ℕ)+1 : K))]
  simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_div, add_zero, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one, pow_succ]
  ring

theorem beta_factorial (k i : ℕ) (h : i+k+1 < p) :
    betaSum (ZMod p) k i =
      (-1 : ZMod p) ^ k * i.factorial * k.factorial / (i+k+1).factorial := by
  induction k generalizing i with
  | zero =>
    have hi := factorial_ne_zero i (p := p) (by omega)
    simp [betaSum, Nat.factorial_succ]
    have hu := cast_pos_ne_zero (show 0 < i+1 by omega) (show i+1 < p by omega)
    push_cast at hu
    field_simp
  | succ k ih =>
    rw [beta_step, ih (i+1) (by omega), ih i (by omega),
      show i+1+k = i+k+1 by omega, show i+(k+1) = i+k+1 by omega,
      Nat.factorial_succ (i+k+1), Nat.factorial_succ i, Nat.factorial_succ k, pow_succ]
    have h₁ := factorial_ne_zero (i+k+1) (p := p) (by omega)
    have h₂ : (↑(i+k+1+1 : ℕ) : ZMod p) ≠ 0 := cast_pos_ne_zero (by omega) (by omega)
    simp only [Nat.cast_mul]
    field_simp
    push_cast
    ring

theorem wilson_split (r s : ℕ) (h : r+s = p-1) :
    (r.factorial : ZMod p) * ((-1 : ZMod p) ^ s * s.factorial) = -1 := by
  rw [← ZMod.cast_descFactorial (by omega : s ≤ p), ← Nat.cast_mul,
    show r = p-1-s by omega, Nat.factorial_mul_descFactorial (by omega), ZMod.wilsons_lemma]

/-- Equation (10), including the exact normalization of the pairing. -/
theorem beta_wilson (hp : 2 < p) {k d i : ℕ} (h : d+k = p-2) (hi : i ≤ d) :
    betaSum (ZMod p) k i = d.factorial * (k.factorial : ZMod p) * weight (ZMod p) d i := by
  have hdeg : i+k+1 < p := by omega
  have hw := wilson_split (p := p) (i+k+1) (d-i) (by omega)
  have he : Odd (k+i+(d-i)) := by
    obtain ⟨l,hl⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact ⟨l-1,by omega⟩
  have hs : (-1 : ZMod p)^k * (-1)^i * (-1)^(d-i) = -1 := by
    rw [← pow_add, ← pow_add, he.neg_one_pow]
  have hrec : ((i+k+1).factorial : ZMod p) * ((-1 : ZMod p)^i * (d-i).factorial) =
      (-1 : ZMod p)^k := by
    apply mul_right_cancel₀ (show (-1 : ZMod p)^(d-i) ≠ 0 from pow_ne_zero _ (by simp))
    have hsq : (-1 : ZMod p)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
    calc
      _ = (-1 : ZMod p)^i * ((i+k+1).factorial * ((-1)^(d-i) * (d-i).factorial)) := by ring
      _ = _ := by
        rw [hw]
        linear_combination (-(-1 : ZMod p)^i) * hs + ((-1 : ZMod p)^k * (-1)^(d-i)) * hsq
  rw [beta_factorial _ _ hdeg, weight]
  have hd := factorial_ne_zero d (p := p) (by omega)
  have hu := factorial_ne_zero _ hdeg
  field_simp
  rw [← hrec]
  ring

theorem weight_prime (hp : 2 < p) {i : ℕ} (hi : i ≤ p-2) :
    weight (ZMod p) (p-2) i = 1 / (i+1 : ZMod p) := by
  have h := beta_wilson hp (k := 0) (d := p-2) (i := i) (by omega) hi
  have he := wilson_split (p := p) (p-2) 1 (by omega)
  have he' : ((p-2).factorial : ZMod p) = 1 := by simpa using he
  simpa [betaSum, he'] using h.symm

end StrongListColoring
