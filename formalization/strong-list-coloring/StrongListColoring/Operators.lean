module
public import StrongListColoring.Cyclic

/-! Polynomial evaluation, the left inverse and nondegeneracy of the pairing. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {K V : Type*} [Field K]

def endT (K : Type*) [Field K] (u v : V) (a b : ℕ) : Module.End K (MvPolynomial V K) where
  toFun := T u v a b
  map_add' f g := by
    simp only [T,M,Ω,mul_add,map_add]
    ring
  map_smul' c f := by
    simp only [RingHom.id_apply, ← C_mul', T_scale]

theorem PolynomialIn.evaluate {u v : V} {a b : ℕ} {B : MvPolynomial V K → MvPolynomial V K}
    (h : PolynomialIn (T u v a b) B) :
    ∃ q : Polynomial K, ∀ f, Polynomial.aeval (endT K u v a b) q f = B f := by
  induction h with
  | id => exact ⟨1,fun f => by rw [map_one]; rfl⟩
  | sub _ _ hg hh =>
    obtain ⟨q,hq⟩ := hg
    obtain ⟨r,hr⟩ := hh
    exact ⟨q-r,fun f => by rw [map_sub,LinearMap.sub_apply,hq,hr]⟩
  | scale c _ hg =>
    obtain ⟨q,hq⟩ := hg
    refine ⟨Polynomial.C c * q, fun f => ?_⟩
    rw [map_mul, Polynomial.aeval_C, mul_apply_eq_comp, Module.algebraMap_end_apply, hq, ← C_mul']
  | step _ hg =>
    obtain ⟨q,hq⟩ := hg
    refine ⟨Polynomial.X * q, fun f => ?_⟩
    rw [map_mul, Polynomial.aeval_X, mul_apply_eq_comp, hq]; rfl

theorem Bounded.polynomial {u v : V} {d : V → ℕ} {f : MvPolynomial V K} (hf : Bounded d f)
    {B} (hb : PolynomialIn (T u v (d u) (d v)) B) : Bounded d (B f) := by
  induction hb with
  | id => exact hf
  | sub _ _ h g => exact h.sub g
  | scale c _ h => exact h.const_mul c
  | step _ h => exact (h.timesD u v).omega

variable {p : ℕ} [Fact p.Prime]

def L (u v : V) (a b : ℕ) (q : Polynomial K) (f : MvPolynomial V K) :=
  Polynomial.aeval (endT K u v a b) q (Ω u v (a+1) (b+1) f)

/-- Equation (7) with a genuine univariate polynomial in the endomorphism ΩM. -/
theorem leftInverse {u v : V} (huv : u ≠ v) (d : V → ℕ) (hp : d u + d v + 2 < p) :
    ∃ q : Polynomial (ZMod p),
      (∀ f, Bounded d f → L u v (d u) (d v) q (M u v f) = f) ∧
      (∀ f, Bounded (raise u v d) f → Bounded d (L u v (d u) (d v) q f)) ∧
      (∀ f, GraphSpan (raise u v d) f → GraphSpan d (L u v (d u) (d v) q f)) := by
  obtain ⟨B,hB,hInv⟩ := polynomialInverse huv d hp
  obtain ⟨q,hq⟩ := hB.evaluate
  refine ⟨q,?_,?_,?_⟩ <;> intro f hf <;> rw [L,hq]
  · exact (hInv f hf).1
  · exact hf.omega.polynomial hB
  · exact (GraphSpan.omega huv hf).polynomial huv hB

variable [Fintype V]

theorem pairing_symmetry (d : V → ℕ) (f g : MvPolynomial V K) :
    pairing d f g = (-1 : K)^(∑ i, d i) * pairing d g f := by
  rw [pairing,pairing,contract_swap,← Finset.prod_pow_eq_pow_sum, mul_div_assoc]

theorem pairing_nondegenerate {d : V → ℕ} (hd : ∀ i, d i < p)
    {f : MvPolynomial V (ZMod p)} (hf : Bounded d f) (hn : f ≠ 0) :
    ∃ g, Bounded d g ∧ pairing d f g ≠ 0 := by
  obtain ⟨i,hi⟩ := exists_coeff_ne_zero hn
  have hle := (bounded_iff ..).mp hf i (mem_support_iff.mpr hi)
  let j : V →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun x => d x - i x)
  have he (x : V) : i x + j x = d x := Nat.add_sub_of_le (hle x)
  refine ⟨monomial j 1,bounded_mono d j 1 (fun _ => Nat.sub_le ..),?_⟩
  rw [pairing]
  apply div_ne_zero _ (norm_ne_zero hd)
  rw [f.as_sum,contract_sum_left,sum_eq_single_of_mem i (mem_support_iff.mpr hi)]
  · rw [contract_mono,mul_one]
    apply mul_ne_zero hi
    apply prod_ne_zero_iff.mpr
    intro x _
    rw [raw,ite_eq_left (he x)]
    have := he x
    have := hd x
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) (factorial_ne_zero _ (by omega)))
      (factorial_ne_zero _ (by omega))
  · intro l _ hl
    have h : ∃ x, l x + j x ≠ d x := by
      by_contra! h
      exact hl (Finsupp.ext fun x => Nat.add_right_cancel ((h x).trans (he x).symm))
    obtain ⟨x,hx⟩ := h
    rw [contract_mono,kernel,prod_eq_zero (mem_univ x) (by simp [raw,hx]),mul_zero]

end StrongListColoring
