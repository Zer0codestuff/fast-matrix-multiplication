module
public import StrongListColoring.Pairing

/-! Multiplication and differentiation are adjoints up to the two factorial ratios. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {K V : Type*} [Field K] [Fintype V]

theorem kernel_x (u : V) (d : V → ℕ) (i j : V →₀ ℕ) :
    kernel K (bump u d) (Finsupp.single u 1 + i) j =
      -(↑(d u+1 : ℕ) - (j u : K)) * kernel K d i j := by
  unfold kernel
  rw [← mul_prod_erase _ _ (mem_univ u), ← mul_prod_erase _ (fun x => raw K (d x) (i x) (j x))
    (mem_univ u), ← mul_assoc]
  simp only [bump, ite_true, add_apply, Finsupp.single_eq_same, raw_x]
  congr 1
  apply prod_congr rfl
  intro x hx
  simp [(mem_erase.mp hx).1]

theorem kernel_y (u : V) (d : V → ℕ) (i j : V →₀ ℕ) (hi : i u ≤ d u) :
    kernel K (bump u d) i j = (j u : K) * kernel K d i (j - Finsupp.single u 1) := by
  unfold kernel
  rw [← mul_prod_erase _ _ (mem_univ u), ← mul_prod_erase _
    (fun x => raw K (d x) (i x) ((j-Finsupp.single u 1 : V →₀ ℕ) x)) (mem_univ u), ← mul_assoc]
  simp only [bump, ite_true, Finsupp.tsub_apply, Finsupp.single_eq_same, raw_y _ _ _ hi]
  congr 1
  apply prod_congr rfl
  intro x hx
  simp [(mem_erase.mp hx).1]

theorem contract_x (u : V) (d : V → ℕ) (f g : MvPolynomial V K) :
    contract (bump u d) (X u * f) g = -contract d f (dy u (d u + 1) g) := by
  induction f using MvPolynomial.induction_on' with
  | add f f' hf hf' => rw [mul_add, contract_add_left, hf, hf', contract_add_left, neg_add]
  | monomial i a =>
    induction g using MvPolynomial.induction_on' with
    | add f g hf hg =>
      have he : dy u (d u + 1) (f+g) = dy u (d u + 1) f + dy u (d u + 1) g := by
        simp only [dy, map_add]; ring
      rw [contract_add, hf, hg, he, contract_add, neg_add]
    | monomial j b =>
      rw [dy, X_mul_pderiv_monomial, nsmul_eq_mul, ← map_natCast (C (σ := V) (R := K)),
        ← map_natCast (C (σ := V) (R := K)) (j u), contract_sub, contract_scale,
        contract_scale, X, monomial_mul_monomial, contract_mono, contract_mono, kernel_x]
      ring

theorem contract_sum_left {E : Type*} (d : V → ℕ) (g : MvPolynomial V K)
    (s : Finset E) (f : E → MvPolynomial V K) :
    contract d (∑ e ∈ s, f e) g = ∑ e ∈ s, contract d (f e) g := by
  induction s using Finset.induction_on with
  | empty => simp [contract,Finsupp.sum]
  | @insert e s he ih => rw [sum_insert he, sum_insert he, contract_add_left, ih]

theorem contract_y (u : V) (d : V → ℕ) (f g : MvPolynomial V K) (hf : f.degreeOf u ≤ d u) :
    contract (bump u d) f g = contract d f (pderiv u g) := by
  rw [f.as_sum, contract_sum_left, contract_sum_left]
  apply sum_congr rfl
  intro i hi
  induction g using MvPolynomial.induction_on' with
  | add f g h h' => rw [contract_add, map_add, contract_add, h, h']
  | monomial j b =>
    rw [pderiv_monomial, contract_mono, contract_mono, kernel_y u d i j
      ((monomial_le_degreeOf u hi).trans hf)]
    ring

theorem contract_M {u v : V} (huv : u ≠ v) {d : V → ℕ} {f : MvPolynomial V K}
    (hf : Bounded d f) (g : MvPolynomial V K) :
    contract (raise u v d) (M u v f) g =
      contract d f (Ω u v (d u+1) (d v+1) g) := by
  have he : raise u v d = bump v (bump u d) := by
    funext x; simp only [raise,bump]; omega
  have h₁ : contract (raise u v d) (X u * f) g =
      -contract d f (dy u (d u+1) (pderiv v g)) := by
    rw [he, contract_y _ _ _ _ (by simpa [bump,huv.symm] using hf.timesX u v), contract_x]
  have h₂ : contract (raise u v d) (X v * f) g =
      -contract d f (dy v (d v+1) (pderiv u g)) := by
    rw [raise, contract_y _ _ _ _ (hf.timesX v u), contract_x]
  have hΩ : Ω u v (d u+1) (d v+1) g =
      dy v (d v+1) (pderiv u g) - dy u (d u+1) (pderiv v g) := by
    unfold Ω dy D
    rw [pderiv_comm v u]
    ring
  rw [M, D, sub_mul, contract_sub_left, h₁, h₂, hΩ, contract_sub]
  ring

theorem bump_prod (u : V) (d : V → ℕ) (a : ℕ → K) (c : K) (h : a (d u+1) = c * a (d u)) :
    ∏ x, a (bump u d x) = c * ∏ x, a (d x) := by
  rw [← mul_prod_erase _ _ (mem_univ u), ← mul_prod_erase _ (fun x => a (d x)) (mem_univ u),
    ← mul_assoc]
  simp only [bump, ite_true, h]
  congr 1
  exact prod_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]

theorem contract_omega {u v : V} (huv : u ≠ v) {d : V → ℕ} {f : MvPolynomial V K}
    (hf : Bounded d f) (g : MvPolynomial V K) :
    contract d (Ω u v (d u+1) (d v+1) g) f = contract (raise u v d) g (M u v f) := by
  rw [contract_swap d, contract_swap (raise u v d) g, contract_M huv hf, raise,
    bump_prod u _ (fun i => (-1 : K)^i) (-1) (by simp [pow_succ, mul_comm]),
    bump_prod v _ (fun i => (-1 : K)^i) (-1) (by simp [pow_succ, mul_comm])]
  ring

theorem norm_raise {u v : V} (huv : u ≠ v) (d : V → ℕ) :
    normFactor K (raise u v d) = ((d u : K)+1) * (d v+1) * normFactor K d := by
  rw [normFactor, normFactor, raise,
    bump_prod u _ (fun i => (i.factorial : K)) (↑(d u)+1)
      (by simp [bump,huv,Nat.factorial_succ]),
    bump_prod v _ (fun i => (i.factorial : K)) (↑(d v)+1) (by simp [Nat.factorial_succ])]
  ring

theorem M_adjoint {u v : V} (huv : u ≠ v) {d : V → ℕ} {f : MvPolynomial V K}
    (hf : Bounded d f) (g : MvPolynomial V K) :
    pairing (raise u v d) (M u v f) g =
      pairing d f (Ω u v (d u+1) (d v+1) g) / (((d u : K)+1) * (d v+1)) := by
  rw [pairing, pairing, contract_M huv hf, norm_raise huv]
  simp [div_eq_mul_inv, mul_comm, mul_assoc]

theorem omega_adjoint {p : ℕ} [Fact p.Prime] {u v : V} (huv : u ≠ v) {d : V → ℕ}
    (hp : d u + d v + 2 < p) {f : MvPolynomial V (ZMod p)}
    (hf : Bounded d f) (g : MvPolynomial V (ZMod p)) :
    pairing d (Ω u v (d u+1) (d v+1) g) f =
      (((d u : ZMod p)+1) * (d v+1)) * pairing (raise u v d) g (M u v f) := by
  have hu := cast_pos_ne_zero (show 0 < d u+1 by omega) (show d u+1 < p by omega)
  have hv := cast_pos_ne_zero (show 0 < d v+1 by omega) (show d v+1 < p by omega)
  push_cast at hu hv
  rw [pairing, pairing, contract_omega huv hf, norm_raise huv]
  field_simp

end StrongListColoring
