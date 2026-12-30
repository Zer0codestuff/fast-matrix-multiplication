module
public import StrongListColoring.Alternation

/-! The clique Vandermonde and central coefficients, with arbitrary auxiliary slots. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset Equiv
open scoped Classical
variable {K B W : Type*} [Field K] [Fintype B] {n p : ℕ}

def cliques (K B W : Type*) [Field K] [Fintype B] (n : ℕ) :
    MvPolynomial (Slots B W n) K :=
  ∏ b : B, ∏ i : Fin n, ∏ j ∈ Ioi i, D K (.inl (b,j)) (.inl (b,i))

def exps (W : Type*) (σ : GroupBlock B n) : Slots B W n →₀ ℕ :=
  ∑ b, ∑ i, Finsupp.single (.inl (b,i)) (σ b i).val

@[simp] theorem exps_left (σ : GroupBlock B n) (b : B) (i : Fin n) :
    exps W σ (.inl (b,i)) = (σ b i).val := by
  simp [exps, Finsupp.single_apply, ite_and]

@[simp] theorem exps_right (σ : GroupBlock B n) (w : W) :
    exps W σ (.inr w) = 0 := by simp [exps]

theorem vandermonde_expansion :
    cliques K B W n =
      ∑ σ : GroupBlock B n, C (signBlock K σ) * monomial (exps W σ) 1 := by
  let Xb (b : B) (i : Fin n) := (X (.inl (b,i)) : MvPolynomial (Slots B W n) K)
  have he (b : B) : (∏ i : Fin n, ∏ j ∈ Ioi i, (Xb b j - Xb b i)) =
      ∑ σ : Perm (Fin n), C (sgn K σ) * ∏ i : Fin n, Xb b i ^ (σ i).val := by
    rw [← Matrix.det_vandermonde, ← Matrix.det_transpose, Matrix.det_apply']
    simp [Matrix.vandermonde_apply, sgn]
  change (∏ b, ∏ i, ∏ j ∈ Ioi i, (Xb b j - Xb b i)) = _
  simp_rw [he]
  rw [Fintype.prod_sum (fun b (σ : Perm (Fin n)) =>
      C (sgn K σ) * ∏ i : Fin n, Xb b i ^ (σ i).val)]
  apply sum_congr rfl
  intro σ _
  rw [prod_mul_distrib, ← map_prod, signBlock, exps, monomial_sum_one]
  simp_rw [monomial_sum_one, ← X_pow_eq_monomial]
  rfl

variable [Fact p.Prime]

theorem alt_injective (hp : 2 < p) (f : MvPolynomial (Slots B W n) (ZMod p))
    (t : Slots B W n →₀ ℕ) (ht : (alt f).coeff t ≠ 0) (b : B) :
    Function.Injective (fun i => t (.inl (b,i))) := by
  intro i j hij
  by_contra hne
  let τ : GroupBlock B n := fun a => if b = a then swap i j else 1
  have hs : signBlock (ZMod p) τ = -1 := by
    rw [signBlock, prod_eq_single b]
    · simp [τ, sgn, Perm.sign_swap hne]
    · intro a _ ha; simp [τ, ha.symm, sgn]
    · simp
  have hm : t.mapDomain (act W τ) = t := by
    ext x
    obtain ⟨y,rfl⟩ := (act W τ).surjective x
    rw [Finsupp.mapDomain_apply_of_injective (act W τ).injective]
    rcases y with ⟨a,k⟩ | w
    · rw [act_left]
      by_cases h : b = a
      · subst a
        by_cases hi : k = i
        · subst k; simpa [τ] using hij
        by_cases hj : k = j
        · subst k; simpa [τ] using hij.symm
        simp [τ, Equiv.swap_apply_of_ne_of_ne hi hj]
      · simp [τ,h]
    · rfl
  have he := coeff_rename_mapDomain (act W τ) (act W τ).injective (alt f) t
  rw [hm] at he
  have hh := congrArg (fun q : MvPolynomial (Slots B W n) (ZMod p) => q.coeff t)
    (alt_transform f τ)
  rw [coeff_C_mul, hs, he, neg_one_mul] at hh
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using cast_pos_ne_zero (show 0 < 2 by decide) hp
  exact mul_ne_zero h2 ht (by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact hh)

theorem central_identity (f : MvPolynomial (Slots B W n) K)
    (t : Slots B W n →₀ ℕ) (q : GroupBlock B n)
    (hq : ∀ b i, t (.inl (b,i)) + (q b i).val = n-1) :
    (f * cliques K B W n).coeff (t + exps W q) = signBlock K q * (alt f).coeff t := by
  rw [vandermonde_expansion, mul_sum, coeff_sum, alt, coeff_sum, mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft q)
  intro σ
  let a := t.mapDomain (act W σ).symm
  have ha (x) : a x = t (act W σ x) := Finsupp.mapDomain_equiv_apply t x
  have hmap : a.mapDomain (act W σ) = t := by
    ext x
    rw [Finsupp.mapDomain_equiv_apply, ha, Equiv.apply_symm_apply]
  have hc := coeff_rename_mapDomain (act W σ) (act W σ).injective f a
  rw [hmap] at hc
  have he : t + exps W q = a + exps W (q * σ) := by
    ext x
    rw [add_apply, add_apply, ha]
    rcases x with ⟨b,i⟩ | w
    · simp only [act_left, exps_left, Pi.mul_apply, Perm.mul_apply, hq]
    · simp
  change _ = (f * (C (signBlock K (q * σ)) * monomial (exps W (q * σ)) 1)).coeff _
  rw [coeff_C_mul, hc, he, mul_left_comm f, coeff_C_mul, coeff_mul_monomial, signBlock_mul]
  ring

/-- A nonzero central coefficient in every clique slot. Auxiliary exponents stay bounded. -/
theorem cliqueCoefficient [Fintype W] (hp : 2 < p) (hn : n + 1 = p)
    {d : Slots B W n → ℕ} (hd : ∀ i, d i < p) (hL : ∀ i, d (.inl i) = p-2)
    {f : MvPolynomial (Slots B W n) (ZMod p)} (hf : Bounded d f) (hi : shift 1 f = f)
    (h : ¬ Difference d f) :
    ∃ t, (f * cliques (ZMod p) B W n).coeff t ≠ 0 ∧
      (∀ i, t (.inl i) = p-2) ∧ (∀ w, t (.inr w) ≤ d (.inr w)) := by
  obtain ⟨t,ht⟩ := exists_coeff_ne_zero (alt_ne_zero (by omega) hd hL hf hi h)
  have hdeg := (bounded_iff ..).mp (alt_bounded hL hf) t (mem_support_iff.mpr ht)
  have ht' (b : B) (i : Fin n) : t (.inl (b,i)) ≤ p-2 := (hdeg _).trans (hL _).le
  let e (b : B) (i : Fin n) : Fin n := ⟨p-2-t (.inl (b,i)), by omega⟩
  have inj (b : B) : Function.Injective (e b) := by
    intro i j he
    apply alt_injective hp f t ht b
    change t (.inl (b,i)) = t (.inl (b,j))
    have hh := congrArg Fin.val he
    change p-2-t (.inl (b,i)) = p-2-t (.inl (b,j)) at hh
    have := ht' b i
    have := ht' b j
    omega
  let q : GroupBlock B n := fun b => Equiv.ofBijective (e b) (Finite.injective_iff_bijective.mp (inj b))
  have hq (b : B) (i : Fin n) : t (.inl (b,i)) + (q b i).val = n-1 := by
    change t (.inl (b,i)) + (p-2-t (.inl (b,i))) = _
    have := ht' b i
    omega
  refine ⟨t + exps W q, ?_, ?_, ?_⟩
  · rw [central_identity f t q hq]
    exact mul_ne_zero (left_ne_zero_of_mul (show signBlock (ZMod p) q * signBlock (ZMod p) q ≠ 0
      by rw [signBlock_sq]; exact one_ne_zero)) ht
  · rintro ⟨b,i⟩
    rw [add_apply, exps_left, hq]; omega
  · intro w
    simpa using hdeg (.inr w)

end StrongListColoring
