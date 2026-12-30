module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! The Cayley operators on dehomogenized binary forms.
The two integer arguments of Ω are the homogeneous degrees before differentiation. -/
@[expose] public section
noncomputable section
namespace StrongListColoring

open MvPolynomial Finset
open scoped Classical
variable {K V : Type*} [Field K]

def D (K : Type*) [Field K] (u v : V) : MvPolynomial V K := X u - X v

def M (u v : V) (f : MvPolynomial V K) := D K u v * f

def Ω (u v : V) (a b : ℕ) (f : MvPolynomial V K) :=
  b * pderiv u f - a * pderiv v f + D K u v * pderiv u (pderiv v f)

def shift (c : K) : MvPolynomial V K →ₐ[K] MvPolynomial V K := aeval fun i => X i + C c

@[simp] theorem shift_X (c : K) (i : V) : shift c (X i) = X i + C c := by simp [shift]
@[simp] theorem shift_C (c x : K) : shift (V := V) c (C x) = C x := by simp [shift]
@[simp] theorem shift_D (c : K) (u v : V) : shift c (D K u v) = D K u v := by
  simp [D]

theorem shift_diff (c : K) (i : V) (f : MvPolynomial V K) :
    shift c (pderiv i f) = pderiv i (shift c f) := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h g => simp [h, g]
  | mul_X f j h =>
    by_cases hj : j = i
    · subst j
      simp only [pderiv_mul, pderiv_X_self, map_add, map_mul, shift_X, h, map_one,
        pderiv_C, add_zero]
    · simp only [pderiv_mul, pderiv_X_of_ne hj, map_add, map_mul, shift_X, h, map_zero,
        pderiv_C, add_zero]

theorem shift_omega (c : K) (u v : V) (a b : ℕ) (f : MvPolynomial V K) :
    shift c (Ω u v a b f) = Ω u v a b (shift c f) := by
  simp [Ω, shift_diff]

theorem omega_mul {u v : V} (huv : u ≠ v) (a b : ℕ) (f : MvPolynomial V K) :
    Ω u v (a+1) (b+1) (D K u v * f) =
    (a + b + 2 : MvPolynomial V K) * f + D K u v * Ω u v a b f := by
  simp only [Ω, D, pderiv_mul, map_sub, map_add, pderiv_X_self, pderiv_X_of_ne huv,
    pderiv_X_of_ne huv.symm, pderiv_one, map_zero, Nat.cast_add, Nat.cast_one]
  ring

/-- Equation (6), with the original degrees a and b. -/
theorem omega_power {u v : V} (huv : u ≠ v) (a b k : ℕ) (f : MvPolynomial V K) :
    Ω u v (a+k) (b+k) (D K u v ^ k * f) =
      (k * (a + b + k + 1) : MvPolynomial V K) * (D K u v ^ (k-1) * f) +
      D K u v ^ k * Ω u v a b f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, pow_succ', mul_assoc, omega_mul huv, ih]
    cases k with
    | zero => simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, pow_zero, Nat.sub_self]; ring
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, Nat.cast_add, pow_succ]
      ring

def Bounded (d : V → ℕ) (f : MvPolynomial V K) := ∀ i, f.degreeOf i ≤ d i

theorem bounded_iff (d : V → ℕ) (f : MvPolynomial V K) :
    Bounded d f ↔ ∀ m ∈ f.support, ∀ i, m i ≤ d i := by
  exact ⟨fun h _ hm i => (monomial_le_degreeOf i hm).trans (h i),
    fun h i => degreeOf_le_iff.mpr fun m hm => h m hm i⟩

theorem Bounded.add {d : V → ℕ} {f g : MvPolynomial V K}
    (hf : Bounded d f) (hg : Bounded d g) : Bounded d (f+g) :=
  fun i => (degreeOf_add_le i f g).trans (max_le (hf i) (hg i))

theorem Bounded.sub {d : V → ℕ} {f g : MvPolynomial V K}
    (hf : Bounded d f) (hg : Bounded d g) : Bounded d (f-g) := by
  exact fun i => (degreeOf_sub_le i f g).trans (max_le (hf i) (hg i))

theorem Bounded.mul {d e : V → ℕ} {f g : MvPolynomial V K}
    (hf : Bounded d f) (hg : Bounded e g) : Bounded (d + e) (f*g) :=
  fun i => (degreeOf_mul_le i f g).trans (Nat.add_le_add (hf i) (hg i))

theorem Bounded.const_mul {d : V → ℕ} {f : MvPolynomial V K}
    (hf : Bounded d f) (c : K) : Bounded d (C c * f) :=
  fun i => (degreeOf_C_mul_le f i c).trans (hf i)

def bump (u : V) (d : V → ℕ) : V → ℕ := fun i => d i + if i = u then 1 else 0

def raise (u v : V) (d : V → ℕ) := bump u (bump v d)

theorem Bounded.mono {d e : V → ℕ} {f : MvPolynomial V K}
    (hf : Bounded d f) (hle : ∀ i, d i ≤ e i) : Bounded e f := fun i => (hf i).trans (hle i)

theorem Bounded.timesX {d : V → ℕ} {f : MvPolynomial V K} (hf : Bounded d f) (u : V) :
    Bounded (bump u d) (X u * f) := by
  intro i
  apply (degreeOf_mul_le ..).trans
  rw [degreeOf_X, add_comm]
  exact Nat.add_le_add_right (hf i) _

theorem Bounded.timesD {d : V → ℕ} {f : MvPolynomial V K} (hf : Bounded d f) (u v : V) :
    Bounded (raise u v d) (D K u v * f) := by
  rw [D, sub_mul]
  exact ((hf.timesX u).mono fun i => by simp only [raise, bump]; omega).sub
    ((hf.timesX v).mono fun i => by simp only [raise, bump]; omega)

theorem Bounded.dx {u : V} {d : V → ℕ} {f : MvPolynomial V K}
    (hf : Bounded (bump u d) f) : Bounded d (pderiv u f) := by
  rw [bounded_iff]
  intro m hm i
  rw [mem_support_iff, coeff_pderiv] at hm
  have hh := (bounded_iff ..).mp hf _ (mem_support_iff.mpr (left_ne_zero_of_mul hm)) i
  simpa [bump, Finsupp.single_apply] using hh

def dy (u : V) (a : ℕ) (f : MvPolynomial V K) := (a : MvPolynomial V K) * f - X u * pderiv u f

theorem Bounded.dy {u : V} {d : V → ℕ} {f : MvPolynomial V K}
    (hf : Bounded (bump u d) f) : Bounded d (StrongListColoring.dy u (d u + 1) f) := by
  rw [bounded_iff]
  intro m hm i
  by_contra! h
  have he (m : V →₀ ℕ) : (X u * pderiv u f).coeff m = f.coeff m * m u := by
    clear hf hm
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg => simp [mul_add, hf, hg, add_mul]
    | monomial n r =>
      rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← map_natCast (C (σ := V) (R := K)), coeff_C_mul, coeff_monomial]
      split
      · subst n
        simp [mul_comm]
      · simp
  have hcast : ((d u + 1 : ℕ) : MvPolynomial V K) = C (↑(d u + 1 : ℕ) : K) := by simp
  rw [mem_support_iff, StrongListColoring.dy, AddMonoidAlgebra.coeff_sub, sub_apply, hcast, coeff_C_mul, he] at hm
  by_cases hc : f.coeff m = 0
  · simp [hc] at hm
  have hi := (bounded_iff ..).mp hf m (mem_support_iff.mpr hc) i
  by_cases hiu : i = u
  · subst i
    have hu : m u = d u + 1 := by simp [bump] at hi; omega
    rw [hu, mul_comm, sub_self] at hm
    contradiction
  · simp [bump, hiu] at hi
    omega

theorem Bounded.omega {u v : V} {d : V → ℕ} {f : MvPolynomial V K}
    (hf : Bounded (raise u v d) f) :
    Bounded d (Ω u v (d u + 1) (d v + 1) f) := by
  have hh : raise u v d = bump v (bump u d) := by
    funext i
    simp only [raise, bump]
    omega
  have hg : Bounded (bump v (bump u d)) f := hh ▸ hf
  have he : Ω u v (d u + 1) (d v + 1) f =
      StrongListColoring.dy v (d v + 1) (pderiv u f) -
      StrongListColoring.dy u (d u + 1) (pderiv v f) := by
    unfold Ω StrongListColoring.dy D
    rw [pderiv_comm v u]
    ring
  rw [he]
  exact ((Bounded.dx (u := u) (d := bump v d) hf).dy).sub hg.dx.dy

end StrongListColoring
