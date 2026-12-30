module
public import StrongListColoring.Factorization

/-! Evaluation of vertical bracket contractions, with the normalization of equation (11). -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {K V : Type*} [Field K]

theorem diff_away {W : Type*} (i : V → W) (w : W) (hi : ∀ x, i x ≠ w)
    (f : MvPolynomial V K) : pderiv w (rename i f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h g => simp [h,g]
  | mul_X _ x h => rw [map_mul,rename_X,pderiv_mul,h,pderiv_X_of_ne (hi x),zero_mul,mul_zero,add_zero]

theorem omega_pure (u : V) (a : ℕ) (f g : MvPolynomial V K) :
    Ω (.inl u) (.inr u) a a (purePair f g) =
      purePair (pderiv u f) (dy u a g) - purePair (dy u a f) (pderiv u g) := by
  have hl (q : MvPolynomial V K) :
      pderiv (Sum.inl u) (rename (Sum.inr : V → V ⊕ V) q) = 0 :=
    diff_away _ _ (fun _ => Sum.inr_ne_inl) _
  have hr (q : MvPolynomial V K) :
      pderiv (Sum.inr u) (rename (Sum.inl : V → V ⊕ V) q) = 0 :=
    diff_away _ _ (fun _ => Sum.inl_ne_inr) _
  simp only [Ω, D, purePair, dy, pderiv_mul, hl, hr, pderiv_rename Sum.inl_injective,
    pderiv_rename Sum.inr_injective, map_sub, map_mul, map_natCast, rename_X,
    zero_mul, mul_zero, zero_add, add_zero]
  ring

variable [Fintype V]

theorem contract_euler {d : V → ℕ} {u : V} {f : MvPolynomial V K}
    (hf : Bounded (bump u d) f) (g : MvPolynomial V K) :
    contract d (pderiv u f) (dy u (d u+1) g) - contract d (dy u (d u+1) f) (pderiv u g) =
      -((d u : K)+1) * contract (bump u d) f g := by
  rw [← contract_y u d _ _ (hf.dy u), show dy u (d u+1) f = (↑(d u+1 : ℕ) : MvPolynomial V K) * f - X u * pderiv u f from rfl, contract_sub_left, contract_x,
    ← map_natCast (C (σ := V) (R := K)), contract_scale_left, Nat.cast_add, Nat.cast_one]
  ring

theorem contract_E (d : V → ℕ) {f g : MvPolynomial V K} (hf : Bounded d f) (hg : Bounded d g) :
    contract (dup d) (E K d) (purePair f g) =
      (∏ x, ((-1 : K)^(d x) * (d x).factorial)) * contract d f g := by
  induction d using degree_induction generalizing f g with
  | h0 =>
    rw [bounded_zero_const hf, bounded_zero_const hg, E_zero,
      show dup (0 : V → ℕ) = 0 by ext (i | i) <;> rfl, purePair, rename_C, rename_C, ← map_mul]
    have hc (a b : K) : contract (0 : V → ℕ) (C a) (C b) = a*b := by
      change contract _ (monomial 0 a) (monomial 0 b) = _
      rw [contract_mono]; simp [kernel,raw]
    rw [hc]
    change contract 0 (monomial 0 (1 : K)) (monomial 0 _) = _
    rw [contract_mono]
    simp [kernel,raw]
  | step u d ih =>
    rw [dup_bump, E_bump]
    have he := contract_M (u := Sum.inl u) (v := Sum.inr u) Sum.inl_ne_inr
      (E_word (K := K) d).span.bounded (purePair f g)
    change contract _ (D K _ _ * E K d) _ =
      contract _ _ (Ω _ _ (d u+1) (d u+1) _) at he
    rw [he, omega_pure, contract_sub, ih hf.dx hg.dy, ih hf.dy hg.dx,
      ← mul_sub, contract_euler hf g,
      bump_prod u d (fun i => (-1 : K)^i * i.factorial) (-(↑(d u)+1)) (by
        rw [pow_succ,Nat.factorial_succ]; push_cast; ring)]
    ring

theorem contract_vertical (d k : V → ℕ) {f g : MvPolynomial V K}
    (hf : Bounded d f) (hg : Bounded d g) :
    (∏ x, ((d x+1).factorial : K)) *
      contract (dup (k+d)) (E K (k+d)) (E K k * purePair f g) =
      (∏ x, ((-1 : K)^(d x) * ((k+d) x).factorial * ((k+d) x+1).factorial)) *
      contract d f g := by
  induction k using degree_induction with
  | h0 =>
    rw [zero_add,E_zero,one_mul,contract_E d hf hg,← mul_assoc,← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro x _
    ring
  | step u k ih =>
    have he : bump u k + d = bump u (k+d) := by ext x; simp [bump]; omega
    rw [he, dup_bump, E_bump k, mul_assoc]
    have hb : Bounded (dup (k+d)) (E K k * purePair f g) := by
      apply ((E_word (K := K) k).span.bounded.mul (hf.pair hg)).mono
      rintro (x | x) <;> exact le_rfl
    have hh := contract_omega (u := Sum.inl u) (v := Sum.inr u) Sum.inl_ne_inr hb (E K (bump u (k+d)))
    change contract _ (Ω _ _ ((k+d) u+1) ((k+d) u+1) _) _ =
      contract _ _ (D K _ _ * _) at hh
    rw [← hh, omega_E, contract_scale_left, mul_left_comm, ih, ← mul_assoc]
    congr 1
    rw [← mul_prod_erase _ (fun x => (-1 : K)^(d x) * ((k+d) x).factorial * ((k+d) x+1).factorial)
      (mem_univ u), ← mul_prod_erase _ (fun x =>
      (-1 : K)^(d x) * (bump u (k+d) x).factorial * (bump u (k+d) x+1).factorial) (mem_univ u),
      ← mul_assoc]
    congr 1
    · simp only [bump, ite_true, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    · exact prod_congr rfl fun x hx => by simp [(mem_erase.mp hx).1,bump]

variable {p : ℕ} [Fact p.Prime]

theorem wilson_padding (hp : 2 < p) {d k : ℕ} (h : k+d = p-2) :
    ((d+1).factorial : ZMod p) * k.factorial = (-1 : ZMod p)^d := by
  have he := wilson_split (p := p) (d+1) k (by omega)
  apply mul_right_cancel₀ (pow_ne_zero k (show (-1 : ZMod p) ≠ 0 by simp))
  have ho : Odd (d+k) := by
    obtain ⟨l,hl⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact ⟨l-1, by omega⟩
  rw [← pow_add,ho.neg_one_pow,mul_assoc,mul_comm (k.factorial : ZMod p)]
  exact he

/-- Equation (11) in tensor form, for every pair of bounded forms. -/
theorem projection_vertical (hp : 2 < p) (d k : V → ℕ) (h : ∀ i, k i + d i = p-2)
    {f g : MvPolynomial V (ZMod p)} (hf : Bounded d f) (hg : Bounded d g) :
    π p V (E (ZMod p) k * purePair f g) =
      (∏ i, (((d i).factorial : ZMod p) * (k i).factorial)) * pairing d f g := by
  have hdeg : k+d = fun _ => p-2 := funext h
  have hw := contract_vertical d k hf hg
  rw [hdeg, dup_const] at hw
  have ht := wilson_split (p := p) (p-2) 1 (by omega)
  have he : ((p-2).factorial : ZMod p) = 1 := by simpa using ht
  simp only [he, show p-2+1 = p-1 by omega, ZMod.wilsons_lemma, mul_one, prod_mul_distrib,
    prod_const, card_univ] at hw
  have h₁ := norm_ne_zero (p := p) (d := d) (by intro i; have := h i; omega)
  have h₂ : (∏ i, ((d i+1).factorial : ZMod p)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    have := h i
    exact factorial_ne_zero _ (by omega)
  have hs : (-1 : ZMod p)^Fintype.card V * (-1)^Fintype.card V = 1 := by rw [← mul_pow]; simp
  have hw' : (∏ x, (-1 : ZMod p)^(d x)) =
      (∏ i, ((d i+1).factorial : ZMod p)) * (∏ i, ((k i).factorial : ZMod p)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun x _ => (wilson_padding hp (h x)).symm
  rw [hw'] at hw
  rw [projection_formula, pairing, norm_prime, div_one, pairing, prod_mul_distrib]
  change _ = normFactor (ZMod p) d * _ * (contract d f g / normFactor (ZMod p) d)
  rw [mul_comm (normFactor _ _), mul_assoc, mul_div_cancel₀ _ h₁]
  unfold line
  apply mul_left_cancel₀ h₂
  rw [mul_left_comm _ ((-1 : ZMod p)^Fintype.card V), hw]
  linear_combination ((∏ i, ((d i+1).factorial : ZMod p)) * (∏ i, ((k i).factorial : ZMod p)) *
    contract d f g) * hs

end StrongListColoring
