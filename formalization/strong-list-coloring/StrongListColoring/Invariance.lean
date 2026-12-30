module
public import StrongListColoring.Dual

/-! Translation invariance of the binary pairing, simultaneously in every slot. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {V K : Type*} [Field K]

theorem bounded_mono (d : V → ℕ) (i : V →₀ ℕ) (a : K) (hi : ∀ x, i x ≤ d x) :
    Bounded d (monomial i a) := by
  by_cases h : a = 0
  · subst a; intro x; simp
  intro x
  rw [degreeOf_monomial_eq _ _ h]
  exact hi x

theorem bounded_zero_const {f : MvPolynomial V K} (hf : Bounded 0 f) : f = C (f.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · simp [hm]
  have hn : m ∉ f.support := fun hmem => hm (Finsupp.ext fun i =>
    Nat.eq_zero_of_le_zero ((monomial_le_degreeOf i hmem).trans (hf i)))
  rw [notMem_support_iff.mp hn, coeff_C_of_ne_zero hm]

theorem shift_dy (u : V) (a : ℕ) (c : K) (f : MvPolynomial V K) :
    shift c (dy u a f) = dy u a (shift c f) - C c * pderiv u (shift c f) := by
  simp only [dy, map_sub, map_mul, shift_X, shift_diff, map_natCast]
  ring

variable [Fintype V]

theorem contract_scale_left (d : V → ℕ) (f g : MvPolynomial V K) (c : K) :
    contract d (C c * f) g = c * contract d f g := by
  rw [contract_swap, contract_scale, contract_swap d f, mul_left_comm]

theorem degree_induction {P : (V → ℕ) → Prop} (h0 : P 0)
    (step : ∀ u d, P d → P (bump u d)) (d : V → ℕ) : P d := by
  by_cases h : ∀ x, d x = 0
  · rw [show d = 0 from funext h]
    exact h0
  push Not at h
  obtain ⟨u,hu⟩ := h
  let e (x : V) := d x - if x = u then 1 else 0
  have he : bump u e = d := by
    funext x; by_cases h : x = u
    · subst x; simp [bump,e]; omega
    simp [bump,e,h]
  rw [← he]
  exact step u e (degree_induction h0 step e)
termination_by ∑ x, d x
decreasing_by
  apply sum_lt_sum
  · intro i _; omega
  · exact ⟨u,mem_univ _,by simp; omega⟩

theorem contract_shift (d : V → ℕ) (f g : MvPolynomial V K)
    (hf : Bounded d f) (hg : Bounded d g) (c : K) :
    contract d (shift c f) (shift c g) = contract d f g := by
  induction d using degree_induction generalizing f g with
  | h0 =>
    rw [bounded_zero_const hf, bounded_zero_const hg, shift_C, shift_C]
  | step u d ih =>
    rw [f.as_sum, map_sum, contract_sum_left, contract_sum_left]
    apply sum_congr rfl
    intro m hm
    have h := (bounded_iff ..).mp hf m hm
    by_cases hmu : m u = 0
    · have hq : Bounded d (monomial m (f.coeff m)) := bounded_mono _ _ _ (by
        intro x; by_cases hx : x = u
        · simp [hx,hmu]
        simpa [bump,hx] using h x)
      rw [contract_y _ _ _ _ (hq.shift c u), contract_y _ _ _ _ (hq u),
        ← shift_diff, ih _ _ hq hg.dx]
    let r := m - Finsupp.single u 1
    let q := monomial r (f.coeff m)
    have hq : Bounded d q := bounded_mono _ _ _ (by
      intro x
      have hh := h x
      simp only [bump] at hh
      simp only [r, Finsupp.tsub_apply, Finsupp.single_apply]
      omega)
    have he : monomial m (f.coeff m) = X u * q := by
      rw [X, show q = monomial r (f.coeff m) from rfl, monomial_mul_monomial, one_mul]
      apply congrArg (fun n => monomial n (f.coeff m))
      ext x
      simp only [r, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hx : x = u
      · subst x; simp; omega
      simp [hx]
    rw [he, map_mul, shift_X, add_mul, contract_add_left, contract_x, contract_scale_left,
      contract_y _ _ _ _ (hq.shift c u), contract_x, ← ih q (dy u (d u+1) g) hq hg.dy,
      shift_dy, contract_sub, contract_scale]
    ring

theorem pairing_shift (d : V → ℕ) (f g : MvPolynomial V K)
    (hf : Bounded d f) (hg : Bounded d g) (c : K) :
    pairing d (shift c f) (shift c g) = pairing d f g := by
  rw [pairing, pairing, contract_shift d f g hf hg]

end StrongListColoring
