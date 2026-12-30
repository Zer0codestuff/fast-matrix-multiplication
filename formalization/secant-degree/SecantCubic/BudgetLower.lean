import SecantCubic.BudgetPfaffian
import SecantCubic.SkewPencil
import SecantCubic.SliceCoordinates
import SecantCubic.KoszulPacking
import SecantCubic.Polarization

/-!
# Section 9: Unconditional Fixed-Budget Lower Bound and Exact Range Below 3/2

Unconditional formalization of Section 9 of the manuscript across all three cubic formats
`kappa in {(3), (2,1), (1,1,1)}`:
- Pure-tensor coordinate upper bound `p <= a * dim V_kappa(d)` for every nonzero homogeneous
  degree-`p` polynomial of directional budget `a` (`hasBudgetForm_deg_le`), enabling an
  unconditional exact definition of `Pa_cubic kappa a d` (`Pa_cubic`).
- Exact characterizations `HasBudgetForm kappa (balancedDim kappa d) a p <-> p <= Pa_cubic kappa a d`,
  `Pa_cubic kappa 0 d = 0`, and `alphaDeg kappa d r = r + 1 <-> r + 1 <= Pa_cubic kappa 1 d`.
- Slice-index swap symmetry (`sliceIndex_swap`) showing the linear skew matrix `A(T)` built from
  any `AdmissibleSkewPencil kappa` is skew-symmetric as a polynomial matrix.
- Unconditional Pfaffian witness construction (`exists_budget_pfaffian_of_pencil`) combining
  `full_substitution`, `direct_sum_skew_rank`, `exists_slice_tensor`, `principal_invertible`,
  and `BudgetPfaffian`.
- Unconditional Theorem B lower bound `liminf_{d -> infty} Pa_cubic kappa a d / d >= H_kappa kappa a / 2`
  (`Pa_cubic_liminf_ge`) and unconditional exact first degree `alphaDeg kappa d floor(c*d) = floor(c*d) + 1`
  for every `0 < c < 3/2` and all sufficiently large `d` (`cubic_alpha_exact_below_three_halves`).
-/

noncomputable section

namespace SecantCubic

open Finset Matrix Module MvPolynomial Filter SecantThreshold
open scoped Classical Kronecker

section DirectionalBudgetMax

/-- Pullback of a homogeneous degree-`p` polynomial under linear combinations of variables is
homogeneous of degree `p`. -/
private theorem isHomogeneous_aeval_linear {σ τ : Type*} [Fintype τ]
    {L : σ → τ → ℂ} {p : ℕ} {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous p) :
    (MvPolynomial.aeval (fun i : σ => ∑ x : τ, C (L i x) * X x) P).IsHomogeneous p := by
  let sub : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
    MvPolynomial.aeval (fun i : σ => ∑ x : τ, C (L i x) * X x)
  have hlin : ∀ i : σ, (∑ x : τ, C (L i x) * X x : MvPolynomial τ ℂ).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun x _ => by
      simpa using (isHomogeneous_C τ (L i x)).mul (isHomogeneous_X ℂ x)
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = p := by
    have hw := hP (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at hw
    simpa [Finsupp.sum] using hw
  have hmon : sub (monomial m (P.coeff m)) =
      C (P.coeff m) * ∏ i ∈ m.support, (∑ x : τ, C (L i x) * X x) ^ m i := by
    rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [map_pow, aeval_X]
  change (sub (monomial m (P.coeff m))).IsHomogeneous p
  rw [hmon]
  have hprod : (∏ i ∈ m.support, (∑ x : τ, C (L i x) * X x) ^ m i).IsHomogeneous
      (∑ i ∈ m.support, m i) :=
    IsHomogeneous.prod m.support _ _ fun i _ => by
      simpa using (hlin i).pow (m i)
  rw [hdeg] at hprod
  simpa using (isHomogeneous_C τ (P.coeff m)).mul hprod

/-- Unconditional finite upper bound on the degree of any nonzero homogeneous budget-`a` form:
expressing `P` in a basis of pure tensors caps the degree in each basis coordinate at `a`,
so `p <= a * dim V_kappa(D)`. -/
theorem hasBudgetForm_deg_le {κ : CubicFormat} {D : κ.Color → ℕ} {a p : ℕ}
    (h : HasBudgetForm κ D a p) :
    p ≤ a * Fintype.card (SymBasisIdx κ D) := by
  obtain ⟨P, hPne, hPhom, hPbud⟩ := h
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℂ (Set.range (pureTensor (κ := κ) (D := D)))
  rw [span_pureTensor_eq_top] at hs_span
  let _ : Finite s := hs_li.finite
  let _ : Fintype s := Fintype.ofFinite _
  have hcard : Fintype.card s = Fintype.card (SymBasisIdx κ D) := by
    have h1 := finrank_span_eq_card hs_li
    rw [Subtype.range_coe, hs_span, finrank_top, Module.finrank_pi] at h1
    exact h1.symm
  choose v hv using fun x : s => hs_sub x.property
  let sub : CubicPoly κ D →ₐ[ℂ] MvPolynomial s ℂ :=
    MvPolynomial.aeval (fun idx : SymBasisIdx κ D => ∑ x : s, C (pureTensor (v x) idx) * X x)
  have heval_sub : ∀ y : s → ℂ,
      eval y (sub P) = eval (∑ x : s, y x • pureTensor (v x)) P := by
    intro y
    have hcomp : (eval y).comp sub.toRingHom = eval (∑ x : s, y x • pureTensor (v x)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [sub]
      · intro idx
        rw [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_ofClass,
          RingHom.coe_ofClass, eval_X]
        dsimp only [sub]
        rw [aeval_X, map_sum, Finset.sum_apply]
        refine sum_congr rfl fun x _ => ?_
        rw [map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact DFunLike.congr_fun hcomp P
  have hsub_ne : sub P ≠ 0 := by
    have hexT : ∃ T : SymTensor κ D, eval T P ≠ 0 := by
      by_contra! hall
      exact hPne (MvPolynomial.funext fun T => by rw [hall T, map_zero])
    obtain ⟨T, hT⟩ := hexT
    have hmem : T ∈ Submodule.span ℂ (Set.range (fun x : s => (x : SymTensor κ D))) := by
      rw [Subtype.range_coe, hs_span]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨y, hy⟩ := hmem
    have hy' : ∑ x : s, y x • pureTensor (v x) = T := by
      rw [← hy]
      exact sum_congr rfl fun x _ => by rw [hv x]
    intro h0
    apply hT
    rw [← hy', ← heval_sub y, h0, map_zero]
  have hsub_hom : (sub P).IsHomogeneous p := isHomogeneous_aeval_linear hPhom
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hsub_ne
  have hm_sum : ∑ x : s, m x = p := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hsub_hom (mem_support_iff.mp hm)
  have hm_le : ∀ x₀ : s, m x₀ ≤ a := by
    intro x₀
    by_contra hgt
    push Not at hgt
    let k := m x₀
    -- Evaluate `sub P` along coordinate `x₀` as a polynomial in `X` over `ℂ` for any fixed `y`.
    have hdeg_y : ∀ y : s → ℂ,
        ((MvPolynomial.aeval (fun x : s =>
          if x = x₀ then (Polynomial.X : Polynomial ℂ) else Polynomial.C (y x))) (sub P)).coeff k = 0 := by
      intro y
      let φ : MvPolynomial s ℂ →ₐ[ℂ] Polynomial ℂ :=
        MvPolynomial.aeval (fun x : s => if x = x₀ then Polynomial.X else Polynomial.C (y x))
      let T0 : SymTensor κ D := ∑ x ∈ univ.erase x₀, y x • pureTensor (v x)
      obtain ⟨g, hg, eg⟩ := hPbud T0 (v x₀)
      have heq_poly : φ (sub P) = g := by
        apply Polynomial.funext
        intro z
        have hcomp : (Polynomial.evalRingHom z).comp φ.toRingHom =
            eval (Function.update y x₀ z) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [φ]
          · intro x
            by_cases hx : x = x₀
            · subst hx; simp [φ]
            · simp [φ, hx]
        have h1 : (φ (sub P)).eval z = eval (Function.update y x₀ z) (sub P) :=
          DFunLike.congr_fun hcomp (sub P)
        rw [h1, heval_sub]
        have hvec : ∑ x : s, Function.update y x₀ z x • pureTensor (v x) =
            T0 + z • pureTensor (v x₀) := by
          rw [← Finset.add_sum_erase _ _ (mem_univ x₀), Function.update_self, add_comm]
          congr 1
          unfold T0
          refine sum_congr rfl fun x hx => ?_
          rw [Function.update_of_ne (mem_erase.mp hx).1]
        rw [hvec, eg z]
      rw [heq_poly]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hgt)
    -- Express the coefficient of `X^k` as an evaluation of a multivariate polynomial in `y`.
    let Qk : MvPolynomial s ℂ :=
      ∑ m' ∈ (sub P).support.filter (fun m' => m' x₀ = k),
        monomial (m'.erase x₀) ((sub P).coeff m')
    have hQk_eval : ∀ y : s → ℂ, eval y Qk = 0 := by
      intro y
      rw [← hdeg_y y]
      let φ : MvPolynomial s ℂ →ₐ[ℂ] Polynomial ℂ :=
        MvPolynomial.aeval (fun x : s => if x = x₀ then Polynomial.X else Polynomial.C (y x))
      have hterm : ∀ m' : s →₀ ℕ,
          (φ (monomial m' ((sub P).coeff m'))).coeff k =
          if m' x₀ = k then eval y (monomial (m'.erase x₀) ((sub P).coeff m')) else 0 := by
        intro m'
        have hmon : φ (monomial m' ((sub P).coeff m')) =
            Polynomial.C (eval y (monomial (m'.erase x₀) ((sub P).coeff m'))) *
              Polynomial.X ^ (m' x₀) := by
          rw [monomial_eq, map_mul, aeval_C, Polynomial.algebraMap_eq, eval_monomial]
          simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rw [map_prod]
          simp_rw [map_pow]
          have hprod : (∏ x : s, φ (X x) ^ m' x) =
              Polynomial.C (∏ x : s, y x ^ (m'.erase x₀) x) * Polynomial.X ^ (m' x₀) := by
            rw [← Finset.mul_prod_erase _ _ (mem_univ x₀), ← Finset.mul_prod_erase _ _ (mem_univ x₀)]
            have h0 : φ (X x₀) ^ m' x₀ = Polynomial.X ^ (m' x₀) := by simp [φ]
            have h0' : y x₀ ^ (m'.erase x₀) x₀ = 1 := by simp [Finsupp.erase_same]
            have hrest : (∏ x ∈ univ.erase x₀, φ (X x) ^ m' x) =
                Polynomial.C (∏ x ∈ univ.erase x₀, y x ^ (m'.erase x₀) x) := by
              rw [map_prod]
              refine prod_congr rfl fun x hx => ?_
              have hne : x ≠ x₀ := (mem_erase.mp hx).1
              simp only [φ, aeval_X, ite_eq_right hne, Finsupp.erase_ne hne, map_pow]
            rw [h0, h0', one_mul, hrest, mul_comm]
          rw [hprod, map_mul, mul_assoc]
        rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hmk : m' x₀ = k
        · simp [hmk]
        · simp [Ne.symm hmk, hmk]
      change eval y Qk = (φ (sub P)).coeff k
      conv_rhs => rw [(sub P).as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, hterm]
      rw [← Finset.sum_filter]
      simp [Qk, map_sum]
    have hQk_zero : Qk = 0 := MvPolynomial.funext fun y => by rw [hQk_eval y, map_zero]
    have hc := congrArg (fun R : MvPolynomial s ℂ => R.coeff (m.erase x₀)) hQk_zero
    rw [AddMonoidAlgebra.coeff_zero] at hc
    simp only [Qk, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
    have hm_mem : m ∈ (sub P).support.filter (fun m' => m' x₀ = k) :=
      mem_filter.mpr ⟨hm, rfl⟩
    rw [Finset.sum_eq_single m] at hc
    · simp only [ite_true] at hc
      exact (mem_support_iff.mp hm) hc
    · intro m' hm' hne
      have hne_er : m'.erase x₀ ≠ m.erase x₀ := by
        intro heq
        apply hne
        ext x
        by_cases hx : x = x₀
        · subst hx; exact (mem_filter.mp hm').2
        · have := DFunLike.congr_fun heq x
          simpa [Finsupp.erase_ne hx] using this
      exact ite_eq_right hne_er.symm
    · intro hnot; exact (hnot hm_mem).elim
  calc
    p = ∑ x : s, m x := hm_sum.symm
    _ ≤ ∑ _x : s, a := Finset.sum_le_sum fun x _ => hm_le x
    _ = Fintype.card s * a := by simp
    _ = a * Fintype.card (SymBasisIdx κ D) := by rw [hcard, mul_comm]

theorem hasBudgetForm_zero (κ : CubicFormat) (D : κ.Color → ℕ) (a : ℕ) :
    HasBudgetForm κ D a 0 := by
  refine ⟨1, one_ne_zero, isHomogeneous_one _ _, fun _ _ => ?_⟩
  exact ⟨1, by simp, fun _ => by simp⟩

/-- Largest total degree `P_a(d)` of a nonzero balanced polynomial in format `kappa`
with directional budget `a` (Section 1). Defined unconditionally via `hasBudgetForm_deg_le`. -/
def Pa_cubic (κ : CubicFormat) (a d : ℕ) : ℕ :=
  Nat.findGreatest (HasBudgetForm κ (balancedDim κ d) a)
    (a * Fintype.card (SymBasisIdx κ (balancedDim κ d)))

theorem Pa_cubic_spec (κ : CubicFormat) (a d : ℕ) :
    HasBudgetForm κ (balancedDim κ d) a (Pa_cubic κ a d) :=
  Nat.findGreatest_spec (Nat.zero_le _) (hasBudgetForm_zero κ (balancedDim κ d) a)

theorem le_Pa_cubic {κ : CubicFormat} {a d p : ℕ}
    (h : HasBudgetForm κ (balancedDim κ d) a p) :
    p ≤ Pa_cubic κ a d :=
  Nat.le_findGreatest (hasBudgetForm_deg_le h) h

/-- Exact characterization of `Pa_cubic`: a nonzero budget-`a` form of degree `p` exists iff
`p <= Pa_cubic kappa a d`. -/
theorem hasBudgetForm_iff_le_Pa_cubic (κ : CubicFormat) (a d p : ℕ) :
    HasBudgetForm κ (balancedDim κ d) a p ↔ p ≤ Pa_cubic κ a d :=
  ⟨le_Pa_cubic, fun hp => hasBudgetForm_of_le hp (Pa_cubic_spec κ a d)⟩

/-- Budget zero allows only constants: `P_0(d) = 0` (Theorem B). -/
theorem Pa_cubic_zero (κ : CubicFormat) (d : ℕ) : Pa_cubic κ 0 d = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using hasBudgetForm_deg_le (Pa_cubic_spec κ 0 d))

/-- Exact criterion at degree `r + 1` (Section 9):
`alpha_r = r + 1` if and only if `P_1(d) >= r + 1`. -/
theorem alphaDeg_eq_succ_iff_Pa_cubic (κ : CubicFormat) (d r : ℕ) :
    alphaDeg κ d r = ((r + 1 : ℕ) : WithTop ℕ) ↔ r + 1 ≤ Pa_cubic κ 1 d := by
  rw [alphaDeg_eq_succ_iff_budget_one]
  constructor
  · rintro ⟨q, hq, hbud⟩
    exact hq.trans (le_Pa_cubic hbud)
  · intro hle
    exact ⟨Pa_cubic κ 1 d, hle, Pa_cubic_spec κ 1 d⟩

end DirectionalBudgetMax

section SectionNineConstruction

/-- Swapping the two physical coordinates together with swapping their colors leaves the
symmetric slice multi-index unchanged. -/
theorem sliceIndex_swap {κ : CubicFormat} {d : ℕ} {e₁ e₂ : Fin 3 ≃ Slots κ}
    (h0 : (e₁ 0).1 = (e₂ 0).1) (h1 : (e₁ 1).1 = (e₂ 2).1) (h2 : (e₁ 2).1 = (e₂ 1).1)
    (u v w : Fin d) :
    sliceIndex e₁ u v w = sliceIndex e₂ u w v := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) (2 : Fin 3)
  have hcolor : ∀ i : Fin 3, (e₂ (σ i)).1 = (e₁ i).1 := by
    intro i
    fin_cases i
    · change (e₂ (σ 0)).1 = (e₁ 0).1
      have hσ0 : σ 0 = 0 := by decide
      rw [hσ0]; exact h0.symm
    · change (e₂ (σ 1)).1 = (e₁ 1).1
      have hσ1 : σ 1 = 2 := by decide
      rw [hσ1]; exact h1.symm
    · change (e₂ (σ 2)).1 = (e₁ 2).1
      have hσ2 : σ 2 = 1 := by decide
      rw [hσ2]; exact h2.symm
  have hval : ∀ i : Fin 3, ![u, w, v] (σ i) = ![u, v, w] i := by
    intro i
    fin_cases i
    · change ![u, w, v] (σ 0) = u; rw [show σ 0 = 0 by decide]; rfl
    · change ![u, w, v] (σ 1) = v; rw [show σ 1 = 2 by decide]; rfl
    · change ![u, w, v] (σ 2) = w; rw [show σ 2 = 1 by decide]; rfl
  let τ : Slots κ ≃ Slots κ := e₁.symm.trans (σ.trans e₂)
  have hτ_fst : ∀ s : Slots κ, (τ s).1 = s.1 := fun s => by
    change (e₂ (σ (e₁.symm s))).1 = s.1
    rw [hcolor (e₁.symm s), Equiv.apply_symm_apply]
  funext c
  let act (j : Fin (κ.mult c)) : Fin (κ.mult c) :=
    cast (by rw [hτ_fst ⟨c, j⟩]) (τ ⟨c, j⟩).2
  have hτ_eq : ∀ j : Fin (κ.mult c), τ ⟨c, j⟩ = ⟨c, act j⟩ := fun j =>
    Sigma.ext (hτ_fst ⟨c, j⟩) (cast_heq _ _).symm
  have hinj : Function.Injective act := fun j₁ j₂ hj => by
    have hτ' : τ ⟨c, j₁⟩ = τ ⟨c, j₂⟩ := by rw [hτ_eq, hτ_eq, hj]
    exact eq_of_heq (Sigma.mk.inj (τ.injective hτ')).2
  let π : Equiv.Perm (Fin (κ.mult c)) :=
    Equiv.ofBijective act ((Fintype.bijective_iff_injective_and_card act).mpr ⟨hinj, rfl⟩)
  have hcomp : (fun j : Fin (κ.mult c) => ![u, v, w] (e₁.symm ⟨c, j⟩)) =
      (fun j : Fin (κ.mult c) => ![u, w, v] (e₂.symm ⟨c, j⟩)) ∘ π := by
    funext j
    simp only [Function.comp_apply, π, Equiv.ofBijective_apply]
    have hinv : e₂.symm ⟨c, act j⟩ = σ (e₁.symm ⟨c, j⟩) := by
      rw [← hτ_eq j]
      change e₂.symm (e₂ (σ (e₁.symm ⟨c, j⟩))) = _
      exact e₂.symm_apply_apply _
    rw [hinv, hval]
  unfold sliceIndex
  rw [hcomp]
  exact sortTuple_comp_perm _ π

/-- Unconditional Section 9 Pfaffian construction from any admissible skew pencil `P` of
maximum ordinary rank at most `2 * a`:
combining `full_substitution`, `direct_sum_skew_rank`, `exists_slice_tensor`,
`principal_invertible`, and `BudgetPfaffian` produces a nonzero homogeneous directional
budget-`a` polynomial of degree at least `(compRank P.S / 2) * (d - O(1))`. -/
theorem exists_budget_pfaffian_of_pencil (κ : CubicFormat) {a : ℕ}
    (P : AdmissibleSkewPencil κ) (hrk : maxRank P.S ≤ 2 * a) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ d : ℕ, P.l ≤ d →
      compRank P.S * t * ((d - P.l) / (2 * t)) ≤ Pa_cubic κ a d := by
  obtain ⟨rIdx, cIdx, _, _, hsub_comp⟩ := exists_square_submatrix_compRank P.S
  have hns : NoShrunkSubspace (fun j => (P.S j).submatrix rIdx cIdx) :=
    (compRank_eq_card_iff_noShrunk _).mp hsub_comp
  obtain ⟨t, ht, Z, hdetZ⟩ := full_substitution _ hns
  refine ⟨t, ht, fun d hd => ?_⟩
  let m : ℕ := (d - P.l) / (2 * t)
  let Y := (Fin t ⊕ Fin t) × Fin m
  have hcardY : Fintype.card Y = 2 * t * m := by
    simp only [Y, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have hfit : Fintype.card (Fin P.l) + Fintype.card Y ≤ d := by
    rw [Fintype.card_fin, hcardY]
    have hmul : 2 * t * m ≤ d - P.l := Nat.mul_div_le (d - P.l) (2 * t)
    omega
  obtain ⟨res, phys, hres_inj, hphys_inj, hdisj⟩ := coordinate_partition hfit
  -- Choose a compatible color-slot ordering for every nonzero entry `(j, r, s)`.
  have hex_ord : ∀ (j : Fin P.l) (r s : Fin P.n), P.S j r s ≠ 0 →
      ∃ e : Fin 3 ≃ Slots κ, (e 0).1 = P.genColor j ∧ (e 1).1 = P.color r ∧ (e 2).1 = P.color s :=
    fun j r s h => exists_color_order (P.supported j r s h)
  let ord (j : Fin P.l) (r s : Fin P.n) (h : P.S j r s ≠ 0) : Fin 3 ≃ Slots κ :=
    Classical.choose (hex_ord j r s h)
  have hord0 (j : Fin P.l) (r s : Fin P.n) (h : P.S j r s ≠ 0) :
      (ord j r s h 0).1 = P.genColor j := (Classical.choose_spec (hex_ord j r s h)).1
  have hord1 (j : Fin P.l) (r s : Fin P.n) (h : P.S j r s ≠ 0) :
      (ord j r s h 1).1 = P.color r := (Classical.choose_spec (hex_ord j r s h)).2.1
  have hord2 (j : Fin P.l) (r s : Fin P.n) (h : P.S j r s ≠ 0) :
      (ord j r s h 2).1 = P.color s := (Classical.choose_spec (hex_ord j r s h)).2.2
  -- Define the skew-symmetric linear polynomial matrix `A` on `Fin P.n × Y`.
  let A : Matrix (Fin P.n × Y) (Fin P.n × Y) (CubicPoly κ (balancedDim κ d)) :=
    Matrix.of fun ⟨r, p⟩ ⟨s, q⟩ =>
      ∑ j : Fin P.l, if h : P.S j r s ≠ 0 then
        C (P.S j r s) * X (sliceIndex (ord j r s h) (res j) (phys p) (phys q))
      else 0
  have hA_hom : ∀ x y, (A x y).IsHomogeneous 1 := by
    rintro ⟨r, p⟩ ⟨s, q⟩
    dsimp only [A, of_apply]
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    by_cases h : P.S j r s ≠ 0
    · rw [dite_eq_left h]
      simpa using (isHomogeneous_C (SymBasisIdx κ (balancedDim κ d)) (P.S j r s)).mul
        (isHomogeneous_X ℂ (sliceIndex (ord j r s h) (res j) (phys p) (phys q)))
    · rw [dite_eq_right h]
      exact isHomogeneous_zero (SymBasisIdx κ (balancedDim κ d)) ℂ 1
  have hA_skew : Aᵀ = -A := by
    refine Matrix.ext fun ⟨r, p⟩ ⟨s, q⟩ => ?_
    simp only [transpose_apply, Matrix.neg_apply, A, of_apply, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hsk : P.S j s r = -P.S j r s :=
      congrArg (fun M : Matrix (Fin P.n) (Fin P.n) ℂ => M r s) (P.skew j)
    by_cases h : P.S j r s ≠ 0
    · have h' : P.S j s r ≠ 0 := by rw [hsk]; exact neg_ne_zero.mpr h
      rw [dite_eq_left h', dite_eq_left h]
      have hidx : sliceIndex (ord j s r h') (res j) (phys q) (phys p) =
          sliceIndex (ord j r s h) (res j) (phys p) (phys q) :=
        sliceIndex_swap
          ((hord0 j s r h').trans (hord0 j r s h).symm)
          ((hord1 j s r h').trans (hord2 j r s h).symm)
          ((hord2 j s r h').trans (hord1 j r s h).symm)
          (res j) (phys q) (phys p)
      rw [hidx, hsk, map_neg, neg_mul]
    · have h0 : P.S j r s = 0 := Classical.not_not.mp h
      have h0' : P.S j s r = 0 := by rw [hsk, h0, neg_zero]
      have h' : ¬ P.S j s r ≠ 0 := by rw [h0']; exact not_not.mpr rfl
      rw [dite_eq_right h', dite_eq_right h, neg_zero]
  -- Build the high-rank specialization tensor `T₀` realizing `∑ j, P.S j ⊗ (symDouble (Z j) ⊗ 1_m)`.
  let Tmat (j : Fin P.l) : Matrix Y Y ℂ :=
    symDouble (Z j) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  have hTmat_symm : ∀ j p q, Tmat j p q = Tmat j q p := fun j p q => by
    change symDouble (Z j) p.1 q.1 * (1 : Matrix (Fin m) (Fin m) ℂ) p.2 q.2 =
      symDouble (Z j) q.1 p.1 * (1 : Matrix (Fin m) (Fin m) ℂ) q.2 p.2
    have h1 : symDouble (Z j) p.1 q.1 = symDouble (Z j) q.1 p.1 :=
      congrArg (fun M => M q.1 p.1) (symDouble_transpose (Z j))
    have h2 : (1 : Matrix (Fin m) (Fin m) ℂ) p.2 q.2 =
        (1 : Matrix (Fin m) (Fin m) ℂ) q.2 p.2 := by
      simp [Matrix.one_apply, eq_comm]
    rw [h1, h2]
  obtain ⟨T₀, hT₀⟩ := exists_slice_tensor κ hres_inj hphys_inj hdisj
    (fun j p q => Tmat j p q) hTmat_symm
  have hAT₀ : A.map (eval T₀) = ∑ j : Fin P.l, P.S j ⊗ₖ Tmat j := by
    ext ⟨r, p⟩ ⟨s, q⟩
    simp only [Matrix.map_apply, A, of_apply, map_sum, Matrix.sum_apply, kronecker_apply]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : P.S j r s ≠ 0
    · rw [dite_eq_left h, map_mul, eval_C, eval_X, hT₀]
    · have h0 : P.S j r s = 0 := Classical.not_not.mp h
      simp [h0]
  have hAT₀_skew : (A.map (eval T₀))ᵀ = -(A.map (eval T₀)) := by
    ext x y
    have h := congrArg (fun M => eval T₀ (M x y)) hA_skew
    simpa [Matrix.map_apply] using h
  have hAT₀_rank : compRank P.S * (2 * t * m) ≤ (A.map (eval T₀)).rank := by
    rw [hAT₀]
    exact direct_sum_skew_rank m P.S P.skew rIdx cIdx Z hdetZ
  -- Extract an invertible principal submatrix of `A(T₀)` of even order `2 * k = rank A(T₀)`.
  obtain ⟨J, _, heJ, hcJ, _, _⟩ := greedy_rows (A.map (eval T₀)) (fun _ => 0) 0
    (fun _ => by simp) univ (fun _ => 0) (fun _ _ => le_rfl)
  obtain ⟨hdetJ, hevenJ⟩ := principal_invertible (A.map (eval T₀)) hAT₀_skew J heJ hcJ
  have hJ_rank : J.card = (A.map (eval T₀)).rank := by
    rw [hcJ, ← row_rank, row_rank, rowSpace, coe_univ, Set.image_univ, ← finrank_span_range_row]
  obtain ⟨k, hk_eq⟩ := hevenJ
  have hJ_card : J.card = 2 * k := by omega
  have hk_ge : compRank P.S * t * m ≤ k := by
    have h1 : compRank P.S * (2 * t * m) ≤ 2 * k := by omega
    have h2 : compRank P.S * (2 * t * m) = 2 * (compRank P.S * t * m) := by ring
    omega
  let eJ : Fin (2 * k) ≃ ↥J := (Fintype.equivOfCardEq (by simp [hJ_card])).symm
  let idxJ : Fin (2 * k) → Fin P.n × Y := fun i => (eJ i).val
  -- Define the Pfaffian polynomial `Q` on the `2 * k` principal indices.
  let Q : CubicPoly κ (balancedDim κ d) := pfaffianSum (A.submatrix idxJ idxJ)
  have hQ_hom : Q.IsHomogeneous k :=
    pfaffianSum_isHomogeneous fun i j => hA_hom (idxJ i) (idxJ j)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev : eval T₀ Q = 0 := by rw [h0, map_zero]
    unfold Q at hev
    rw [pfaffianSum_map] at hev
    let M0 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ := (A.map (eval T₀)).submatrix idxJ idxJ
    have hM0_eq : (A.submatrix idxJ idxJ).map (eval T₀) = M0 := rfl
    rw [hM0_eq] at hev
    have hM0_skew : M0ᵀ = -M0 := by
      ext i j
      exact congrArg (fun M => M (idxJ i) (idxJ j)) hAT₀_skew
    have hM0_det : M0.det ≠ 0 := by
      have hsub : M0 = (principal (A.map (eval T₀)) J).submatrix eJ eJ := rfl
      rw [hsub, det_submatrix_equiv_self]
      exact hdetJ
    exact pfaffianSum_ne_zero_of_skew_det_ne_zero M0 hM0_skew hM0_det hev
  -- Verify `CubicBudget a Q`: on any pure direction `v`, `A(pureTensor v) = B * pencil P.S z * B^T`
  -- has rank at most `maxRank P.S <= 2 * a`.
  have hQ_bud : CubicBudget a Q := by
    intro T v
    let M₀ : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ := (A.map (eval T)).submatrix idxJ idxJ
    let M₁ : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ := (A.map (eval (pureTensor v))).submatrix idxJ idxJ
    have hM₁_skew : M₁ᵀ = -M₁ := by
      ext i j
      have h := congrArg (fun M => eval (pureTensor v) (M (idxJ i) (idxJ j))) hA_skew
      simpa [M₁, Matrix.map_apply] using h
    -- Factor `A(pureTensor v) = B * pencil P.S z * Bᵀ`.
    let z : Fin P.l → ℂ := fun j => v (P.genColor j) (res j)
    let B : Matrix (Fin P.n × Y) (Fin P.n) ℂ :=
      Matrix.of fun ⟨r, p⟩ r' => if r = r' then v (P.color r) (phys p) else 0
    have hApure : A.map (eval (pureTensor v)) = B * pencil P.S z * Bᵀ := by
      ext ⟨r, p⟩ ⟨s, q⟩
      simp only [Matrix.map_apply, A, of_apply, map_sum]
      have hrhs : (B * pencil P.S z * Bᵀ) (r, p) (s, q) =
          v (P.color r) (phys p) * pencil P.S z r s * v (P.color s) (phys q) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single s]
        · rw [Matrix.mul_apply, Finset.sum_eq_single r]
          · simp [B]
          · intro r' _ hr'; simp [B, Ne.symm hr']
          · intro hm; exact (hm (mem_univ _)).elim
        · intro s' _ hs'; simp [B, Ne.symm hs']
        · intro hm; exact (hm (mem_univ _)).elim
      rw [hrhs, pencil, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : P.S j r s ≠ 0
      · rw [dite_eq_left h, map_mul, eval_C, eval_X, pure_sliceIndex,
          hord0 j r s h, hord1 j r s h, hord2 j r s h]
        simp only [Matrix.smul_apply, smul_eq_mul, z]
        ring
      · have h0 : P.S j r s = 0 := Classical.not_not.mp h
        simp [h0]
    have hM₁_rank : M₁.rank ≤ 2 * a := by
      have h1 : M₁.rank ≤ (A.map (eval (pureTensor v))).rank :=
        rank_submatrix_le_of_finite_width _ _ _
      have h2 : (A.map (eval (pureTensor v))).rank ≤ (pencil P.S z).rank := by
        rw [hApure]
        exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      exact h1.trans (h2.trans ((pencil_rank_le_maxRank P.S z).trans hrk))
    let g : Polynomial ℂ :=
      pfaffianSum (M₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • M₁.map Polynomial.C)
    refine ⟨g, pfaffianSum_line_degree_le M₀ M₁ hM₁_skew hM₁_rank, fun lam => ?_⟩
    unfold Q g
    change eval (T + lam • pureTensor v) (pfaffianSum (A.submatrix idxJ idxJ)) =
      (Polynomial.evalRingHom lam)
        (pfaffianSum (M₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • M₁.map Polynomial.C))
    rw [pfaffianSum_map (eval (T + lam • pureTensor v)),
      pfaffianSum_map (Polynomial.evalRingHom lam)]
    congr 1
    ext i j
    let term (e : Fin P.l) : CubicPoly κ (balancedDim κ d) :=
      if h : P.S e (idxJ i).1 (idxJ j).1 ≠ 0 then
        C (P.S e (idxJ i).1 (idxJ j).1) *
          X (sliceIndex (ord e (idxJ i).1 (idxJ j).1 h) (res e) (phys (idxJ i).2) (phys (idxJ j).2))
      else 0
    have hL : eval (T + lam • pureTensor v) (A (idxJ i) (idxJ j)) =
        ∑ e : Fin P.l, eval (T + lam • pureTensor v) (term e) := by
      change eval (T + lam • pureTensor v) (∑ e : Fin P.l, term e) = _
      exact map_sum _ _ _
    have hR : Polynomial.evalRingHom lam
        ((M₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • M₁.map Polynomial.C) i j) =
        ∑ e : Fin P.l, (eval T (term e) + lam * eval (pureTensor v) (term e)) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, submatrix_apply,
        smul_eq_mul, map_add, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X, M₀, M₁]
      change eval T (∑ e : Fin P.l, term e) + lam * eval (pureTensor v) (∑ e : Fin P.l, term e) = _
      rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    change eval (T + lam • pureTensor v) (A (idxJ i) (idxJ j)) =
      Polynomial.evalRingHom lam
        ((M₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • M₁.map Polynomial.C) i j)
    rw [hL, hR]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [term]
    by_cases h : P.S e (idxJ i).1 (idxJ j).1 ≠ 0
    · rw [dite_eq_left h, map_mul, eval_C, eval_X, map_mul, eval_C, eval_X, map_mul, eval_C, eval_X]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [dite_eq_right h, map_zero, map_zero, map_zero, mul_zero, add_zero]
  exact hk_ge.trans (le_Pa_cubic ⟨Q, hQ_ne, hQ_hom, hQ_bud⟩)

/-- **Unconditional Theorem B lower bound** across all three cubic formats:
for every `kappa in {(3), (2,1), (1,1,1)}`, `a >= 1`, and `eps > 0`,
`P_a(d) >= (H_kappa(a)/2 - eps) * d` for all sufficiently large `d`. -/
theorem Pa_cubic_liminf_ge (κ : CubicFormat) {a : ℕ} (_ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ((H_kappa κ a : ℝ) / 2 - ε) * (d : ℝ) ≤ (Pa_cubic κ a d : ℝ) := by
  obtain ⟨P, hP_rk, hP_comp⟩ := exists_H_kappa_maximizer κ a
  obtain ⟨t, ht, hbound⟩ := exists_budget_pfaffian_of_pencil κ P hP_rk
  rw [hP_comp] at hbound
  have ht2_pos : (0 : ℝ) < (2 * t : ℕ) := by exact_mod_cast (show 0 < 2 * t by omega)
  let C : ℝ := ((H_kappa κ a : ℝ) / 2) * ((P.l + 2 * t : ℕ) : ℝ)
  filter_upwards [eventually_ge_atTop P.l,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C / ε))] with d hdl hdC
  have hPa_nat := hbound d hdl
  have hPa_real : ((H_kappa κ a * t * ((d - P.l) / (2 * t)) : ℕ) : ℝ) ≤ (Pa_cubic κ a d : ℝ) :=
    Nat.cast_le.mpr hPa_nat
  have hdiv : d - P.l < 2 * t * ((d - P.l) / (2 * t)) + 2 * t := by
    have hdm := Nat.div_add_mod (d - P.l) (2 * t)
    have hmod := Nat.mod_lt (d - P.l) (show 0 < 2 * t by omega)
    omega
  have hd_lt : (d : ℝ) ≤ (2 * (t : ℝ)) * (((d - P.l) / (2 * t) : ℕ) : ℝ) + ((P.l + 2 * t : ℕ) : ℝ) := by
    have hnat : d ≤ 2 * t * ((d - P.l) / (2 * t)) + (P.l + 2 * t) := by omega
    exact_mod_cast hnat
  have hC_le : C ≤ ε * (d : ℝ) := by linarith [(div_le_iff₀ hε).mp hdC]
  have hH_nn : (0 : ℝ) ≤ H_kappa κ a := Nat.cast_nonneg _
  have hmul : ((H_kappa κ a : ℝ) / 2) * (d : ℝ) - C ≤
      (H_kappa κ a : ℝ) * (t : ℝ) * (((d - P.l) / (2 * t) : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hd_lt (show 0 ≤ (H_kappa κ a : ℝ) / 2 by positivity)
    dsimp only [C]
    linarith
  push_cast at hPa_real
  linarith

/-- **Unconditional exact degree range below 3/2** (Theorem A):
for every cubic format `kappa in {(3), (2,1), (1,1,1)}` and every fixed `0 < c < 3/2`,
`alpha_{floor(c*d)} = floor(c*d) + 1` for all sufficiently large `d`. -/
theorem cubic_alpha_exact_below_three_halves (κ : CubicFormat) {c : ℝ}
    (hc0 : 0 < c) (hc : c < 3 / 2) :
    ∀ᶠ d : ℕ in atTop,
      alphaDeg κ d ⌊c * (d : ℝ)⌋₊ = ((⌊c * (d : ℝ)⌋₊ + 1 : ℕ) : WithTop ℕ) := by
  let ε : ℝ := (3 / 2 - c) / 2
  have hε : 0 < ε := by unfold ε; linarith
  have hlow := Pa_cubic_liminf_ge κ (a := 1) le_rfl hε
  rw [H_kappa_one] at hlow
  filter_upwards [hlow,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / ε))] with d hPa hd
  rw [alphaDeg_eq_succ_iff_Pa_cubic]
  have h1 : 1 ≤ ε * (d : ℝ) := by linarith [(div_le_iff₀ hε).mp hd]
  have hfl : (⌊c * (d : ℝ)⌋₊ : ℝ) ≤ c * (d : ℝ) := Nat.floor_le (by positivity)
  have hreal : ((⌊c * (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (Pa_cubic κ 1 d : ℝ) := by
    push_cast
    norm_num at hPa
    dsimp only [ε] at h1 hPa
    linarith
  exact_mod_cast hreal

end SectionNineConstruction

end SecantCubic
