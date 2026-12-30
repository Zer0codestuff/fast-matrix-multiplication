import SecantCubic.Selection
import SecantCubic.SmallHeight
import SecantCubic.BudgetLower
import SecantCubic.WeightedPrefix
import SecantCubic.CubicKoszul
import SecantThreshold.Potential

/-!
# Sections 3-8: Polarization Budget Killing, Cubic Potential Telescoping, and Theorems A & B

Formalization of the cubic potential, telescoping, spectral-limit interface, and main theorem
assemblies across all three cubic formats `kappa in {(3), (2,1), (1,1,1)}`:
- Unconditional Section 3 equivalence: if a homogeneous degree-`p` polynomial `P` has directional
  budget `a`, then its polarization `f` is killed by every block projector of size `a + 1`
  (`cubicProject_eq_zero_of_cubicBudget`).
- Multi-color `CubicState kappa`, `q`-norm potential `CubicState.R`, total mass `3 * p`,
  dimension cap, monotonicity, and discrete Jensen telescoping from Eq. (18) to Eq. (19)
  (`CubicState.telescope_polyF`).
- Narrow, non-vacuous representation-theoretic / quantum de Finetti interface `CubicSpectralLimit`
  matching Sections 3-8 without assuming any bound on `W_cubic`, `Pa_cubic`, `blockCost`, `polyF`,
  `thresholdL`, `H_kappa`, or secant degrees.
- Deductions from `CubicSpectralLimit`:
  * Local step Eq. (18) via `WeightedPrefix.weighted_prefix_ineq` and small-height branching.
  * `PolygonalBound (W_cubic kappa)` (Eq. 19) and `CubicThreshold (W_cubic kappa)` (Eq. 1).
  * Full **Theorem A** (`theorem_A`): Eq. (1), `alpha_{floor(c*d)} = Theta_c(d)` for `0 < c < 2`,
    endpoint divergence `alpha_{r(d)} / d -> infty` whenever `liminf r(d)/d >= 2`, explicit
    `liminf` lower bounds `21*c - 30` on `[3/2, 5/3]` and `c/(2-c)` on `[5/3, 2)`, exact range
    `alpha_{floor(c*d)} = floor(c*d) + 1` for `0 < c < 3/2`, and strict jump
    `alpha_{floor(c*d)} > floor(c*d) + 1` for `c > 3/2`.
  * Section 8 upper bound `Pa_cubic_limsup_le` (`limsup P_a(d)/d <= H_kappa(a)/2`) by deriving
    `maxRank <= 2*a` inside Lean via `cubicProject_absorb` and applying `frobenius_compRank_bound`.
  * Full **Theorem B** (`theorem_B`): combining our unconditional Section 9 lower bound
    `Pa_cubic_liminf_ge` with `Pa_cubic_limsup_le` yields `lim P_a(d)/d = H_kappa(a)/2`
    with exact values `3/2` (`a = 1`) and `3` (`a = 2`), bounds `3a <= H_kappa(a) <= 4a - min(a,2)`,
    and reduced maximizer bounds `n <= 8a - 2`, `l <= n.choose 2`.
-/

noncomputable section

namespace SecantCubic

open Finset Equiv Matrix Module MvPolynomial Filter Topology SecantDegree SecantThreshold
open scoped Classical ComplexOrder MatrixOrder

section BudgetKillsBlocks

/-- Unconditional Section 3 polarization property: if a homogeneous degree-`p` polynomial `P`
has directional budget `a`, then its polarization `f` is killed by every block projector
`cubicProject S` of size `S.card = a + 1`. -/
theorem cubicProject_eq_zero_of_cubicBudget {κ : CubicFormat} {D : κ.Color → ℕ} {a p : ℕ}
    {P : CubicPoly κ D} (_hPhom : P.IsHomogeneous p) (hPbud : CubicBudget a P)
    {f : CubicForm κ D (Fin p)} (hf : CubicInv f) (he : ∀ x, cubicDiag f x = eval x P)
    (S : Finset (Fin p)) (hS : S.card = a + 1) :
    cubicProject S f = 0 := by
  by_contra hne
  let l : Fin p → Option (Fin p) := fun t => if t ∈ S then none else some t
  -- Show `cubicProject S f` is invariant under every per-color permutation preserving `l`.
  have hinv_g : ∀ π : (c : κ.Color) → Perm (Fin p × Fin (κ.mult c)),
      (∀ c t j, l (π c (t, j)).1 = l t) → ∀ w,
      cubicProject S f (moveCubicWord π w) = cubicProject S f w := by
    intro π hπ w
    have hS_iff : ∀ c t j, t ∈ S ↔ (π c (t, j)).1 ∈ S := fun c t j => by
      have h := hπ c t j
      by_cases h1 : t ∈ S <;> by_cases h2 : (π c (t, j)).1 ∈ S <;> simp [l, h1, h2] at h ⊢
    have hout_eq : ∀ c t j, t ∉ S → (π c (t, j)).1 = t := fun c t j ht => by
      have h := hπ c t j
      have ht' : (π c (t, j)).1 ∉ S := fun hmem => ht ((hS_iff c t j).mpr hmem)
      simp only [l, ht, ht', ite_false, Option.some.injEq] at h
      exact h
    have hout_inv : ∀ c t j, t ∉ S → ((π c)⁻¹ (t, j)).1 = t := fun c t j ht => by
      have hnot : ((π c)⁻¹ (t, j)).1 ∉ S := by
        intro hmem
        have h1 := (hS_iff c ((π c)⁻¹ (t, j)).1 ((π c)⁻¹ (t, j)).2).mp hmem
        simp at h1
        exact ht h1
      have h2 := hout_eq c ((π c)⁻¹ (t, j)).1 ((π c)⁻¹ (t, j)).2 hnot
      simp at h2
      exact h2.symm
    let τ : Fin p → (c : κ.Color) → Perm (Fin (κ.mult c)) := fun t c =>
      if ht : t ∉ S then
        { toFun := fun j => (π c (t, j)).2
          invFun := fun j => ((π c)⁻¹ (t, j)).2
          left_inv := fun j => by
            have h1 := hout_eq c t j ht
            have hp : (t, (π c (t, j)).2) = π c (t, j) := Prod.ext h1.symm rfl
            change ((π c)⁻¹ (t, (π c (t, j)).2)).2 = j
            rw [hp]; simp
          right_inv := fun j => by
            have h1 := hout_inv c t j ht
            have hp : (t, ((π c)⁻¹ (t, j)).2) = (π c)⁻¹ (t, j) := Prod.ext h1.symm rfl
            change (π c (t, ((π c)⁻¹ (t, j)).2)).2 = j
            rw [hp]; simp }
      else 1
    let πS : (c : κ.Color) → Perm (Fin p × Fin (κ.mult c)) := fun c =>
      (internalPerm τ c)⁻¹ * π c
    have hπS_fix : ∀ c t j, t ∉ S → πS c (t, j) = (t, j) := by
      intro c t j ht
      change (internalPerm τ c)⁻¹ (π c (t, j)) = (t, j)
      rw [Perm.inv_eq_iff_eq]
      ext
      · simp [internalPerm, hout_eq c t j ht]
      · simp [internalPerm, τ, ht]
    have hsplit : moveCubicWord π w = moveCubicWord πS (moveCubicWord (internalPerm τ) w) := by
      rw [moveCubicWord_mul]
      simp [πS]
    rw [hsplit, cubicProject_sym S f πS hπS_fix]
    -- `internalPerm τ` fixes `S` and commutes with `blockPerm S`, so `cubicProject S` preserves it.
    unfold cubicProject
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    rw [moveCubicWord_mul]
    have hcomm : (fun c => internalPerm τ c * blockPerm S σ c) =
        (fun c => blockPerm S σ c * internalPerm τ c) := by
      funext c
      apply Perm.Disjoint.commute
      intro ⟨t, j⟩
      by_cases ht : t ∈ S
      · left; simp [internalPerm, τ, ht]
      · right; simp [blockPerm, ht]
    rw [hcomm, ← moveCubicWord_mul, hf.2 τ]
  -- `dot (cubicProject S f) f ≠ 0`.
  have hdot_ne : dot (cubicProject S f) f ≠ 0 := by
    have heq : dot (cubicProject S f) f = dot (cubicProject S f) (cubicProject S f) := by
      conv_rhs => rw [← cubicProject_selfAdjoint, cubicProject_idem]
    rw [heq]
    intro h0
    have hpos := energy_pos hne
    rw [energy, h0, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  -- By `cubic_pure_test`, there is an `l`-constant pure evaluation where `cubicEval f ≠ 0`.
  have hex_u : ∃ u : Option (Fin p) → SymFactors κ D,
      cubicEval f (fun t => pureTensor (u (l t))) ≠ 0 := by
    by_contra! hall
    have hdot0 := cubic_pure_test l f (cubicProject S f) hinv_g hall
    apply hdot_ne
    unfold dot at hdot0 ⊢
    rw [← hdot0]
    exact Finset.sum_congr (by ext w; simp) fun _ _ => rfl
  obtain ⟨u, hu_ne⟩ := hex_u
  let u' : Option ↥Sᶜ → SymFactors κ D := fun o =>
    match o with
    | none => u none
    | some t => u (some t.val)
  let φ₀ : Fin p → Option ↥Sᶜ := fun t =>
    if h : t ∈ S then none else some ⟨t, mem_compl.mpr h⟩
  have hc₀_ne : cubicEval f (fun t => pureTensor (u' (φ₀ t))) ≠ 0 := by
    have heq : (fun t => pureTensor (u' (φ₀ t))) = (fun t => pureTensor (u (l t))) := by
      funext t
      by_cases h : t ∈ S <;> simp [φ₀, u', l, h]
    rwa [heq]
  -- Build the polynomial `Q(x) = P(∑_o x o • pureTensor (u' o))` in `Option Sᶜ`.
  let Q : MvPolynomial (Option ↥Sᶜ) ℂ :=
    ∑ φ : Fin p → Option ↥Sᶜ,
      C (cubicEval f (fun t => pureTensor (u' (φ t)))) * ∏ t : Fin p, X (φ t)
  have hQ_eval : ∀ x : Option ↥Sᶜ → ℂ,
      eval x Q = eval (∑ o : Option ↥Sᶜ, x o • pureTensor (u' o)) P := by
    intro x
    rw [← he]
    unfold cubicDiag Q
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X]
    have hprod_sum : ∀ w : CubicWord κ D (Fin p),
        ∏ t : Fin p, (∑ o : Option ↥Sᶜ, x o • pureTensor (u' o)) (slotIdx w t) =
        ∑ φ : Fin p → Option ↥Sᶜ,
          (∏ t : Fin p, x (φ t)) * (∏ t : Fin p, pureTensor (u' (φ t)) (slotIdx w t)) := by
      intro w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.prod_sum,
        Finset.prod_mul_distrib]
    simp_rw [hprod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun φ _ => ?_
    unfold cubicEval
    rw [Finset.sum_mul]
    refine sum_congr rfl fun w _ => by ring
  -- Show `Q.coeff m₀ ≠ 0` at `m₀ = ∑ t, single (φ₀ t) 1`, where `m₀ none = a + 1`.
  let m₀ : Option ↥Sᶜ →₀ ℕ := ∑ t : Fin p, Finsupp.single (φ₀ t) 1
  have hm₀_none : m₀ none = a + 1 := by
    have hsum : ∀ (A : Finset (Fin p)) (g : Fin p → Option ↥Sᶜ →₀ ℕ) (o : Option ↥Sᶜ),
        (∑ t ∈ A, g t) o = ∑ t ∈ A, g t o := by
      intro A g o
      induction A using Finset.induction_on with
      | empty => simp
      | @insert x A hx ih => simp [sum_insert hx, ih]
    unfold m₀
    rw [hsum]
    have hpt : ∀ t : Fin p, (Finsupp.single (φ₀ t) (1 : ℕ)) none = if t ∈ S then 1 else 0 := by
      intro t
      by_cases h : t ∈ S <;> simp [φ₀, h]
    simp_rw [hpt]
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, univ_inter, hS]
  have hQ_coeff : Q.coeff m₀ ≠ 0 := by
    have hprod_mon : ∀ φ : Fin p → Option ↥Sᶜ,
        (∏ t : Fin p, (X (φ t) : MvPolynomial (Option ↥Sᶜ) ℂ)) =
        monomial (∑ t : Fin p, Finsupp.single (φ t) 1) 1 := by
      intro φ
      have hsub : ∀ A : Finset (Fin p),
          (∏ t ∈ A, (X (φ t) : MvPolynomial (Option ↥Sᶜ) ℂ)) =
          monomial (∑ t ∈ A, Finsupp.single (φ t) 1) 1 := by
        intro A
        induction A using Finset.induction_on with
        | empty => simp [monomial_zero']
        | @insert t A ht ih =>
          rw [prod_insert ht, sum_insert ht, ih, MvPolynomial.X, monomial_mul_monomial, one_mul]
      exact hsub univ
    have hQ_as : Q = ∑ φ : Fin p → Option ↥Sᶜ,
        monomial (∑ t : Fin p, Finsupp.single (φ t) 1)
          (cubicEval f (fun t => pureTensor (u' (φ t)))) := by
      unfold Q
      refine sum_congr rfl fun φ _ => ?_
      rw [hprod_mon φ, C_mul_monomial, mul_one]
    rw [hQ_as, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial, eq_comm (a := m₀)]
    let Good : Finset (Fin p → Option ↥Sᶜ) :=
      univ.filter fun φ => (∑ t : Fin p, Finsupp.single (φ t) 1) = m₀
    have hgood_val : ∀ φ ∈ Good,
        cubicEval f (fun t => pureTensor (u' (φ t))) =
        cubicEval f (fun t => pureTensor (u' (φ₀ t))) := by
      intro φ hφ
      have heq_m : (∑ t : Fin p, Finsupp.single (φ t) 1) = m₀ := (mem_filter.mp hφ).2
      have hfib : ∀ o : Option ↥Sᶜ,
          Fintype.card { t : Fin p // φ t = o } = Fintype.card { t : Fin p // φ₀ t = o } := by
        intro o
        have hsum_apply : ∀ (g : Fin p → Option ↥Sᶜ),
            (∑ t : Fin p, Finsupp.single (g t) 1) o = (univ.filter fun t => g t = o).card := by
          intro g
          have hfs : ∀ A : Finset (Fin p),
              (∑ t ∈ A, Finsupp.single (g t) (1 : ℕ)) o = ∑ t ∈ A, (Finsupp.single (g t) 1) o := by
            intro A
            induction A using Finset.induction_on with
            | empty => simp
            | @insert x A hx ih => simp [sum_insert hx, ih]
          rw [hfs, Finset.card_filter]
          refine sum_congr rfl fun t _ => by
            by_cases h : g t = o <;> simp [h]
        have ho := congrArg (fun m : Option ↥Sᶜ →₀ ℕ => m o) heq_m
        rw [hsum_apply φ, hsum_apply φ₀] at ho
        rwa [Fintype.card_subtype, Fintype.card_subtype]
      let σ : Perm (Fin p) :=
        (Equiv.sigmaFiberEquiv φ).symm.trans
          ((Equiv.sigmaCongrRight fun o => Fintype.equivOfCardEq (hfib o)).trans
            (Equiv.sigmaFiberEquiv φ₀))
      have hφ_eq : φ = φ₀ ∘ σ := by
        funext t
        have h2 : (Equiv.sigmaFiberEquiv φ₀).symm (σ t) =
            (Equiv.sigmaCongrRight fun o => Fintype.equivOfCardEq (hfib o))
              ((Equiv.sigmaFiberEquiv φ).symm t) := by
          dsimp only [σ, Equiv.trans_apply]
          exact Equiv.symm_apply_apply _ _
        have h3 : ((Equiv.sigmaFiberEquiv φ₀).symm (σ t)).1 = φ t := by
          rw [h2]; rfl
        exact h3.symm
      rw [hφ_eq]
      exact cubicEval_perm hf σ (fun t => pureTensor (u' (φ₀ t)))
    rw [← Finset.sum_filter]
    change (∑ φ ∈ Good, cubicEval f (fun t => pureTensor (u' (φ t)))) ≠ 0
    rw [sum_congr rfl hgood_val, sum_const, nsmul_eq_mul]
    have hG_pos : 0 < Good.card := Finset.card_pos.mpr ⟨φ₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hG_pos.ne') hc₀_ne
  -- Meanwhile `CubicBudget a P` forces `(φ_y Q).coeff (a + 1) = 0` for all `y`, hence `Q.coeff m₀ = 0`!
  have hdeg_y : ∀ y : Option ↥Sᶜ → ℂ,
      ((MvPolynomial.aeval (fun o : Option ↥Sᶜ =>
        if o = none then (Polynomial.X : Polynomial ℂ) else Polynomial.C (y o))) Q).coeff (a + 1) = 0 := by
    intro y
    let ψ : MvPolynomial (Option ↥Sᶜ) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval (fun o => if o = none then Polynomial.X else Polynomial.C (y o))
    let T0 : SymTensor κ D := ∑ o ∈ univ.erase none, y o • pureTensor (u' o)
    obtain ⟨g, hg, eg⟩ := hPbud T0 (u' none)
    have heq_poly : ψ Q = g := by
      apply Polynomial.funext
      intro z
      have hcomp : (Polynomial.evalRingHom z).comp ψ.toRingHom =
          eval (Function.update y none z) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [ψ]
        · intro o
          by_cases ho : o = none
          · subst ho; simp [ψ]
          · simp [ψ, ho]
      have h1 : (ψ Q).eval z = eval (Function.update y none z) Q := DFunLike.congr_fun hcomp Q
      rw [h1, hQ_eval]
      have hvec : ∑ o : Option ↥Sᶜ, Function.update y none z o • pureTensor (u' o) =
          T0 + z • pureTensor (u' none) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ none), Function.update_self, add_comm]
        congr 1
        unfold T0
        refine sum_congr rfl fun o ho => ?_
        rw [Function.update_of_ne (mem_erase.mp ho).1]
      rw [hvec, eg z]
    rw [heq_poly]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hg)
  let Qk : MvPolynomial (Option ↥Sᶜ) ℂ :=
    ∑ m' ∈ Q.support.filter (fun m' => m' none = a + 1),
      monomial (m'.erase none) (Q.coeff m')
  have hQk_eval : ∀ y : Option ↥Sᶜ → ℂ, eval y Qk = 0 := by
    intro y
    rw [← hdeg_y y]
    let ψ : MvPolynomial (Option ↥Sᶜ) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval (fun o => if o = none then Polynomial.X else Polynomial.C (y o))
    have hterm : ∀ m' : Option ↥Sᶜ →₀ ℕ,
        (ψ (monomial m' (Q.coeff m'))).coeff (a + 1) =
        if m' none = a + 1 then eval y (monomial (m'.erase none) (Q.coeff m')) else 0 := by
      intro m'
      have hmon : ψ (monomial m' (Q.coeff m')) =
          Polynomial.C (eval y (monomial (m'.erase none) (Q.coeff m'))) *
            Polynomial.X ^ (m' none) := by
        rw [monomial_eq, map_mul, aeval_C, Polynomial.algebraMap_eq, eval_monomial]
        simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rw [map_prod]
        simp_rw [map_pow]
        have hprod : (∏ o : Option ↥Sᶜ, ψ (X o) ^ m' o) =
            Polynomial.C (∏ o : Option ↥Sᶜ, y o ^ (m'.erase none) o) * Polynomial.X ^ (m' none) := by
          rw [← Finset.mul_prod_erase _ _ (mem_univ none), ← Finset.mul_prod_erase _ _ (mem_univ none)]
          have h0 : ψ (X none) ^ m' none = Polynomial.X ^ (m' none) := by simp [ψ]
          have h0' : y none ^ (m'.erase none) none = 1 := by simp [Finsupp.erase_same]
          have hrest : (∏ o ∈ univ.erase none, ψ (X o) ^ m' o) =
              Polynomial.C (∏ o ∈ univ.erase none, y o ^ (m'.erase none) o) := by
            rw [map_prod]
            refine prod_congr rfl fun o ho => ?_
            have hne : o ≠ none := (mem_erase.mp ho).1
            simp only [ψ, aeval_X, ite_eq_right hne, Finsupp.erase_ne hne, map_pow]
          rw [h0, h0', one_mul, hrest, mul_comm]
        rw [hprod, map_mul, mul_assoc]
      rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hmk : m' none = a + 1
      · simp [hmk]
      · simp [Ne.symm hmk, hmk]
    change eval y Qk = (ψ Q).coeff (a + 1)
    conv_rhs => rw [Q.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, hterm]
    rw [← Finset.sum_filter]
    simp [Qk, map_sum]
  have hQk_zero : Qk = 0 := MvPolynomial.funext fun y => by rw [hQk_eval y, map_zero]
  have hc := congrArg (fun R : MvPolynomial (Option ↥Sᶜ) ℂ => R.coeff (m₀.erase none)) hQk_zero
  rw [AddMonoidAlgebra.coeff_zero] at hc
  simp only [Qk, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
  have hm₀_mem : m₀ ∈ Q.support.filter (fun m' => m' none = a + 1) :=
    mem_filter.mpr ⟨mem_support_iff.mpr hQ_coeff, hm₀_none⟩
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [ite_true] at hc
    exact hQ_coeff hc
  · intro m' hm' hne
    have hne_er : m'.erase none ≠ m₀.erase none := by
      intro heq
      apply hne
      ext o
      by_cases ho : o = none
      · subst ho; exact (mem_filter.mp hm').2.trans hm₀_none.symm
      · have := DFunLike.congr_fun heq o
        simpa [Finsupp.erase_ne ho] using this
    exact ite_eq_right hne_er.symm
  · intro hnot; exact (hnot hm₀_mem).elim

end BudgetKillsBlocks

section CubicPotentialAndTelescoping

/-- Multi-color letter `(color, column index)` for format `kappa`. -/
abbrev CubicLetter (κ : CubicFormat) := κ.Color × ℕ

/-- Initial `L` columns in every color of format `kappa`. -/
def cubicHeadSet (κ : CubicFormat) (L : ℕ) : Finset (CubicLetter κ) :=
  (univ : Finset κ.Color) ×ˢ Finset.range L

theorem cubicHead_mono {κ : CubicFormat} {L M : ℕ} (h : L ≤ M) :
    cubicHeadSet κ L ⊆ cubicHeadSet κ M :=
  Finset.product_subset_product Subset.rfl (Finset.range_mono h)

/-- Multi-color polarized invariant state with selected Young column lengths `n (c, j)`. -/
structure CubicState (κ : CubicFormat) where
  p : ℕ
  n : CubicLetter κ → ℕ
  sorted : ∀ c : κ.Color, Antitone (fun j => n (c, j))
  total : ∀ c : κ.Color, ∑ j ∈ Finset.range (κ.mult c * p), n (c, j) = κ.mult c * p
  outside : ∀ c j, κ.mult c * p ≤ j → n (c, j) = 0
  f : CubicForm κ (fun c => n (c, 0)) (Fin p)
  inv : CubicInv f
  ne : f ≠ 0

namespace CubicState

variable {κ : CubicFormat} (u : CubicState κ)

/-- `q`-norm column potential `R = (sum_i n_i^q)^(1/q)` (Section 4). -/
def R (q : ℝ) : ℝ := Rq q (cubicHeadSet κ (3 * u.p)) (fun i => (u.n i : ℝ))

/-- Normalized column length `n_i / p` (Section 4). -/
def profile (i : CubicLetter κ) : ℝ := (u.n i : ℝ) / (u.p : ℝ)

def bounded (d : ℕ) : Prop := ∀ c : κ.Color, u.n (c, 0) ≤ d

theorem mult_le_three (c : κ.Color) : κ.mult c ≤ 3 := by
  have hle : κ.mult c ≤ ∑ e : κ.Color, κ.mult e :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)
  rw [κ.sum_mult] at hle
  exact hle

theorem total_mass : ∑ i ∈ cubicHeadSet κ (3 * u.p), (u.n i : ℝ) = 3 * (u.p : ℝ) := by
  rw [← Nat.cast_sum, cubicHeadSet, Finset.sum_product]
  have hcol : ∀ c : κ.Color, ∑ j ∈ Finset.range (3 * u.p), u.n (c, j) = κ.mult c * u.p := by
    intro c
    have hsub : Finset.range (κ.mult c * u.p) ⊆ Finset.range (3 * u.p) :=
      Finset.range_mono (Nat.mul_le_mul_right u.p (mult_le_three c))
    rw [← Finset.sum_subset hsub (fun j _ hj => u.outside c j (by simpa using hj))]
    exact u.total c
  simp_rw [hcol, ← Finset.sum_mul, κ.sum_mult]
  push_cast
  ring

theorem cap {d : ℕ} (hd : u.bounded d) {q : ℝ} (hq : 1 < q) :
    u.R q ≤ (d : ℝ) ^ (1 - 1 / q) * (3 * (u.p : ℝ)) ^ q⁻¹ :=
  potential_cap _ _ hq (Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    (fun i _ => Nat.cast_le.mpr ((u.sorted i.1 (Nat.zero_le i.2)).trans (hd i.1))) u.total_mass

theorem n_le (i : CubicLetter κ) : u.n i ≤ 3 * u.p := by
  by_cases h : i.2 < κ.mult i.1 * u.p
  · have h1 : u.n i ≤ κ.mult i.1 * u.p :=
      (single_le_sum (f := fun j => u.n (i.1, j)) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr h)).trans_eq (u.total i.1)
    exact h1.trans (Nat.mul_le_mul_right u.p (mult_le_three i.1))
  · rw [u.outside i.1 i.2 (by omega)]
    exact Nat.zero_le _

theorem profile_mem (i : CubicLetter κ) : u.profile i ∈ Set.Icc (0 : ℝ) 3 := by
  unfold profile
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos u.p with hp | hp
  · simp [hp]
  · rw [div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < u.p)]
    exact_mod_cast u.n_le i

/-- Horizontal-strip tail transition supporting a surviving block `S`. -/
def Tail (S : Finset (Fin u.p)) (v : CubicState κ) : Prop :=
  S.Nonempty ∧ cubicProject S u.f ≠ 0 ∧ v.p + S.card = u.p ∧
  (∀ i, v.n i ≤ u.n i ∧ u.n i ≤ v.n i + 1) ∧
  ∀ L_v : List (Finset (Fin v.p)),
    CubicCover univ L_v → cubicProjections L_v v.f ≠ 0 →
    ∃ L : List (Finset (Fin u.p)),
      CubicCover univ (S :: L) ∧ L.length = L_v.length ∧
      cubicProjections L (cubicProject S u.f) ≠ 0

theorem R_mono {S v} (h : u.Tail S v) {q : ℝ} (hq : 1 < q) : v.R q ≤ u.R q := by
  have hp := h.2.2.1
  have hq0 : 0 ≤ q := by linarith
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact (sum_le_sum (s := cubicHeadSet κ (3 * v.p)) fun i _ =>
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (h.2.2.2.1 i).1) hq0).trans
    (sum_le_sum_of_subset_of_nonneg (cubicHead_mono (by omega)) fun i _ _ => by positivity)

/-- A terminal partition with small cost, requiring no further type selection. -/
def Finish (η : ℝ) : Prop :=
  ∃ L, CubicCover univ L ∧ cubicProjections L u.f ≠ 0 ∧
    (∀ U ∈ L, 1 ≤ U.card) ∧ (L.map Finset.card).sum = u.p ∧
    (L.length : ℝ) ≤ η * u.p

/-- Telescoping from the local step Eq. (18) to a surviving partition satisfying Eq. (19)
via discrete Jensen (`jensen_blockCost`). -/
theorem telescope_polyF (valid : CubicState κ → Prop) {p₀ : ℕ} {q η : ℝ}
    (hη : 0 < η) (_hq : 1 < q)
    (pay : ∀ s : CubicState κ, valid s → p₀ ≤ s.p →
      s.Finish η ∨ ∃ S v, s.Tail S v ∧ valid v ∧ blockCost S.card ≤ s.R q - v.R q + η * (S.card : ℝ))
    (hu : valid u) :
    ∃ (L : List (Finset (Fin u.p))),
      CubicCover univ L ∧ cubicProjections L u.f ≠ 0 ∧ L.length ≤ u.p ∧
      (1 ≤ u.p → 1 ≤ L.length) ∧
      (1 ≤ L.length →
        (L.length : ℝ) * polyF ((u.p : ℝ) / (L.length : ℝ)) ≤ u.R q + η * (u.p : ℝ) + (p₀ : ℝ)) := by
  have hlist : ∀ s : CubicState κ, valid s →
      ∃ (L : List (Finset (Fin s.p))) (B : List ℕ),
        CubicCover univ L ∧ cubicProjections L s.f ≠ 0 ∧
        L.length = B.length ∧ (∀ b ∈ B, 1 ≤ b) ∧ B.sum = s.p ∧
        (B.map blockCost).sum ≤ s.R q + η * (s.p : ℝ) + (p₀ : ℝ) := by
    intro s hs
    induction s using WellFounded.induction (measure (fun t : CubicState κ => t.p)).wf with
    | h s ih =>
      by_cases small : s.p < p₀
      · obtain ⟨L, hL, hlen, hcards⟩ := singletons_cover (univ : Finset (Fin s.p))
        have hid : ∀ M : List (Finset (Fin s.p)), (∀ U ∈ M, U.card = 1) →
            cubicProjections M s.f = s.f := by
          intro M hM
          induction M with
          | nil => rfl
          | cons U M ihM =>
            obtain ⟨t, rfl⟩ := card_eq_one.mp (hM U (List.mem_cons_self ..))
            change cubicProjections M (cubicProject {t} s.f) = s.f
            rw [cubicProject_singleton s.inv t]
            exact ihM fun V hV => hM V (List.mem_cons_of_mem _ hV)
        refine ⟨L, List.replicate s.p 1, hL, by rw [hid L hcards]; exact s.ne, ?_, ?_, ?_, ?_⟩
        · rw [hlen, card_univ, Fintype.card_fin, List.length_replicate]
        · intro b hb; rw [List.mem_replicate] at hb; exact hb.2.ge
        · simp
        · rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, blockCost_one]
          have hR_nn : 0 ≤ s.R q := by unfold R Rq; positivity
          have hsp : (s.p : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast small.le
          have hηp : 0 ≤ η * (s.p : ℝ) := by positivity
          linarith
      · rcases pay s hs (by omega) with ⟨L,hL,hne,hpos,hsum,hlen⟩ | ⟨S, v, ht, hv, hb⟩
        · refine ⟨L,L.map Finset.card,hL,hne,(List.length_map _).symm,?_,hsum,?_⟩
          · intro b hb
            obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hb
            exact hpos U hU
          · have cost (l : List ℕ) : (l.map blockCost).sum ≤ (l.length : ℝ) := by
              induction l with
              | nil => simp
              | cons x xs ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
                linarith [blockCost_le_one x]
            have h := cost (L.map Finset.card)
            rw [List.length_map] at h
            have hR : 0 ≤ s.R q := by unfold R Rq; positivity
            linarith [Nat.cast_nonneg (α := ℝ) p₀]
        obtain ⟨hSne, _, hpv, _, lift⟩ := ht
        have hScard : 1 ≤ S.card := card_pos.mpr hSne
        obtain ⟨Lv, Bv, hLv, hLv_ne, hlen_v, hBv1, hBv_sum, hBv_cost⟩ :=
          ih v (show v.p < s.p by omega) hv
        obtain ⟨L, hL, hL_len, hL_ne⟩ := lift Lv hLv hLv_ne
        refine ⟨S :: L, S.card :: Bv, hL, hL_ne, ?_, ?_, ?_, ?_⟩
        · simp [hL_len, hlen_v]
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hScard
          · exact hBv1 b hb'
        · simp [hBv_sum, hpv, add_comm]
        · simp only [List.map_cons, List.sum_cons]
          have hp_cast : (s.p : ℝ) = (v.p : ℝ) + (S.card : ℝ) := by exact_mod_cast hpv.symm
          rw [hp_cast]
          linarith only [hb, hBv_cost]
  obtain ⟨L, B, hL, hLne, hlen, hB1, hBsum, hBcost⟩ := hlist u hu
  refine ⟨L, hL, hLne, ?_, ?_, ?_⟩
  · have hlist_ge : ∀ xs : List ℕ, (∀ b ∈ xs, 1 ≤ b) → xs.length ≤ xs.sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hxs
        have hx := hxs x (List.mem_cons_self ..)
        have hrest := ih fun b hb => hxs b (List.mem_cons_of_mem _ hb)
        simp only [List.length_cons, List.sum_cons]
        omega
    have hge : B.length ≤ B.sum := hlist_ge B hB1
    omega
  · intro hp1
    by_contra h0
    have hBl0 : B.length = 0 := by omega
    have hBnil : B = [] := List.eq_nil_of_length_eq_zero hBl0
    rw [hBnil, List.sum_nil] at hBsum
    omega
  · intro hL1
    have hBpos : 0 < B.length := by omega
    let bFn : Fin B.length → ℕ := fun i => B.get i
    have hne_fin : (univ : Finset (Fin B.length)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hBpos)
    have hj := jensen_blockCost (univ : Finset (Fin B.length)) hne_fin bFn
      (fun i _ => hB1 (B.get i) (List.get_mem B i))
    have hlist_sum : ∀ {α : Type} [AddCommMonoid α] (l : List α),
        (∑ i : Fin l.length, l.get i) = l.sum := by
      intro α _ l
      induction l with
      | nil => simp
      | cons x xs ih =>
        change (∑ i : Fin (xs.length + 1), (x :: xs).get i) = (x :: xs).sum
        rw [List.sum_cons, Fin.sum_univ_succ]
        exact congrArg (x + ·) ih
    have hsum_b : (∑ i : Fin B.length, (bFn i : ℝ)) = (u.p : ℝ) := by
      rw [← Nat.cast_sum]
      have hs : (∑ i : Fin B.length, B.get i) = B.sum := hlist_sum B
      rw [hs, hBsum]
    have hsum_c : (∑ i : Fin B.length, blockCost (bFn i)) = (B.map blockCost).sum := by
      have h1 : (B.map blockCost).sum = ∑ i : Fin (B.map blockCost).length, (B.map blockCost).get i :=
        (hlist_sum (B.map blockCost)).symm
      rw [h1]
      refine (Fintype.sum_equiv (finCongr (List.length_map blockCost)) _ _ fun i => ?_).symm
      simp [bFn]
    rw [card_univ, Fintype.card_fin, hsum_b, hsum_c, ← hlen] at hj
    exact hj.trans hBcost

end CubicState

end CubicPotentialAndTelescoping

section SpectralLimitInterface

/-- Normalized `q`-norm weight `w_i = (alpha_i / rho)^(q - 1)` (Section 4). -/
def cubicWeight {κ : CubicFormat} (α : CubicLetter κ → ℝ) (ρ q : ℝ) (i : CubicLetter κ) : ℝ :=
  (α i / ρ) ^ (q - 1)

theorem cubic_weighted_profile {κ : CubicFormat} {α : CubicLetter κ → ℝ} {q ρ : ℝ}
    (hq : 1 < q) (hρ : 0 < ρ) (ha : ∀ i, 0 ≤ α i)
    (ht : Tendsto (fun L => ∑ i ∈ cubicHeadSet κ L, α i ^ q) atTop (𝓝 (ρ ^ q))) :
    Tendsto (fun L => ∑ i ∈ cubicHeadSet κ L, cubicWeight α ρ q i * α i) atTop (𝓝 ρ) := by
  have he (i : CubicLetter κ) : cubicWeight α ρ q i * α i = α i ^ q / ρ ^ (q - 1) := by
    unfold cubicWeight
    rw [Real.div_rpow (ha i) hρ.le, div_mul_eq_mul_div]
    by_cases hz : α i = 0
    · simp [hz, Real.zero_rpow (show q ≠ 0 by linarith)]
    · rw [Real.rpow_sub_one hz, div_mul_cancel₀ _ hz]
  simp_rw [he, ← Finset.sum_div]
  have h := ht.div_const (ρ ^ (q - 1))
  rwa [show ρ ^ q / ρ ^ (q - 1) = ρ by rw [Real.rpow_sub_one hρ.ne']; field_simp] at h

/-- Finite truncated color-supported skew pencil at cutoff `L` (Section 7). -/
structure CubicCutoffPencil (κ : CubicFormat) (L : ℕ) where
  Aux : Type
  [finAux : Fintype Aux]
  [decAux : DecidableEq Aux]
  E : Type
  [finE : Fintype E]
  auxColor : Aux → κ.Color
  genColor : E → κ.Color
  S : E → Matrix (cubicHeadSet κ L ⊕ Aux) (cubicHeadSet κ L ⊕ Aux) ℂ
  skew : ∀ e, (S e)ᵀ = -S e
  supported : ∀ e r s, S e r s ≠ 0 →
    ColorTriple κ (genColor e)
      (Sum.elim (fun i : cubicHeadSet κ L => i.val.1) auxColor r)
      (Sum.elim (fun i : cubicHeadSet κ L => i.val.1) auxColor s)

attribute [instance] CubicCutoffPencil.finAux CubicCutoffPencil.decAux CubicCutoffPencil.finE

/-- Reindexing a `CubicCutoffPencil` into an `AdmissibleSkewPencil` preserves `maxRank` and `compRank`. -/
theorem cubicCutoff_compRank_le_H_kappa {κ : CubicFormat} {L a : ℕ}
    (T : CubicCutoffPencil κ L) (hrk : maxRank T.S ≤ 2 * a) :
    compRank T.S ≤ H_kappa κ a := by
  let I := cubicHeadSet κ L ⊕ T.Aux
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let eE : Fin (Fintype.card T.E) ≃ T.E := (Fintype.equivFin T.E).symm
  let P : AdmissibleSkewPencil κ :=
    { n := Fintype.card I
      l := Fintype.card T.E
      color := fun r => Sum.elim (fun i : cubicHeadSet κ L => i.val.1) T.auxColor (eI r)
      genColor := fun j => T.genColor (eE j)
      S := fun j => (T.S (eE j)).submatrix eI eI
      skew := fun j => by
        ext r s
        exact congrArg (fun M : Matrix I I ℂ => M (eI r) (eI s)) (T.skew (eE j))
      supported := fun j r s hne => T.supported (eE j) (eI r) (eI s) hne }
  have hP_rk : maxRank P.S ≤ 2 * a := by
    obtain ⟨z, hz⟩ := exists_pencil_maxRank P.S
    rw [← hz]
    let z' : T.E → ℂ := fun e => z (eE.symm e)
    have hpen : pencil P.S z = (pencil T.S z').submatrix eI eI := by
      ext r s
      simp only [pencil, P, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, z']
      exact Fintype.sum_equiv eE _ _ fun j => by simp
    rw [hpen, rank_submatrix]
    exact (pencil_rank_le_maxRank T.S z').trans hrk
  have hcomp_eq : compRank T.S ≤ compRank P.S := by
    have h1 := compRank_submatrix_le P.S eI.symm eI.symm eI.symm.injective eI.symm.injective
    have hsub_eq : (fun j : Fin P.l => (P.S j).submatrix eI.symm eI.symm) = fun j => T.S (eE j) := by
      funext j; ext r s; simp [P]
    rw [hsub_eq] at h1
    refine (compRank_le_of_span T.S (fun j => T.S (eE j)) fun e => ?_).trans h1
    exact Submodule.subset_span ⟨eE.symm e, by simp⟩
  exact hcomp_eq.trans (compRank_le_H_kappa P hP_rk)

/-- Unconditional linear upper bound at every fixed directional budget. -/
theorem Pa_cubic_linear (κ : CubicFormat) (a d : ℕ) :
    Pa_cubic κ a d ≤ 8 * a + 8 * (8 * a + 1)^3 * (d + 1) := by
  obtain ⟨P,hne,hhom,hbud⟩ := Pa_cubic_spec κ a d
  obtain ⟨f,hf,he⟩ := cubic_polarization P hhom
  have hn : f ≠ 0 := by
    intro hz
    exact hne (MvPolynomial.funext fun x => by rw [← he,hz]; simp [cubicDiag])
  by_contra! h
  obtain ⟨S,hs,hS⟩ := cubic_cluster hf hn (fun _ => le_rfl) h
  exact hS (cubicProject_eq_zero_of_cubicBudget hhom hbud hf he S hs)

private theorem negligible_remainder {κ : CubicFormat} (u : ℕ → CubicState κ)
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    (hh : ∀ c : κ.Color, Tendsto (fun j => (u j).profile (c, 0)) atTop (𝓝 0))
    (a : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∃ H : ℕ, (u j).bounded H ∧
      ((8 * a + 8 * (8 * a + 1)^3 * (H + 1) : ℕ) : ℝ) < ε * (u j).p := by
  let A := 8 * a
  let C := 8 * (8 * a + 1)^3
  have ht : Tendsto (fun j => ((u j).p : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hbound : ∀ᶠ j in atTop, ∀ c : κ.Color, ((A + C * ((u j).n (c,0) + 1) : ℕ) : ℝ) < ε * (u j).p := by
    refine eventually_all.mpr fun c => ?_
    have hlim : Tendsto (fun j => ((A : ℝ) + C) / (u j).p + C * (u j).profile (c,0))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (A : ℝ) + C)).div_atTop ht).add
        ((hh c).const_mul (C : ℝ))
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      hlim.eventually (gt_mem_nhds hε)] with j hj h
    change ((A : ℝ) + C) / (u j).p + C * (↑((u j).n (c,0)) / (u j).p) < ε at h
    rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hj] at h
    have h' : (A : ℝ) + C * (↑((u j).n (c,0)) + 1) < ε * (u j).p := by linarith
    push_cast; exact h'
  filter_upwards [hbound] with j hj
  have hne : (univ : Finset κ.Color).Nonempty := by
    cases κ <;> exact ⟨⟨0, by decide⟩, mem_univ _⟩
  obtain ⟨c,_,hc⟩ := exists_max_image univ (fun c : κ.Color => (u j).n (c,0)) hne
  exact ⟨_,fun i => hc i (mem_univ i),hj c⟩

/-- Vanishing normalized heights force every fixed block size to survive. -/
theorem cubic_smallHeight {κ : CubicFormat} (u : ℕ → CubicState κ)
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    (hh : ∀ c : κ.Color, Tendsto (fun j => (u j).profile (c, 0)) atTop (𝓝 0))
    (b : ℕ) (hb : 1 ≤ b) : ∀ᶠ j in atTop,
      ∃ S : Finset (Fin (u j).p), S.card = b ∧ cubicProject S (u j).f ≠ 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  filter_upwards [negligible_remainder u hp hh a zero_lt_one] with j hj
  obtain ⟨H,hH,h⟩ := hj
  rw [one_mul] at h
  exact cubic_cluster (u j).inv (u j).ne hH (by exact_mod_cast h)

/-- Even the entire remaining cover costs sublinearly many blocks. -/
theorem cubic_smallHeight_finish {κ : CubicFormat} (u : ℕ → CubicState κ)
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    (hh : ∀ c : κ.Color, Tendsto (fun j => (u j).profile (c, 0)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ j in atTop, (u j).Finish η := by
  let a := ⌈2 / η⌉₊
  have ha : 1 ≤ (η / 2) * ((a : ℝ) + 1) := by
    have h := (div_le_iff₀ hη).mp (show 2 / η ≤ (a : ℝ) from Nat.le_ceil _)
    linarith
  filter_upwards [negligible_remainder u hp hh a (half_pos hη)] with j hj
  obtain ⟨H,hH,h⟩ := hj
  obtain ⟨L,hL,hne,hpos,hs,hl⟩ := cubic_packing a (u j).inv (u j).ne hH
  refine ⟨L,hL,hne,hpos,hs,?_⟩
  have hdiv : (((u j).p / (a + 1) : ℕ) : ℝ) * ((a : ℝ) + 1) ≤ (u j).p := by
    exact_mod_cast Nat.div_mul_le_self (u j).p (a + 1)
  have he := mul_le_mul_of_nonneg_left hdiv (half_pos hη).le
  have hf := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) ((u j).p / (a+1)))
  have ht := (Nat.cast_le (α := ℝ)).mpr hl
  rw [Nat.cast_add] at ht
  linarith

/-- Column data from an extremal nonzero weight under position-equivariant maps. -/
def CubicState.Selected {κ : CubicFormat} (u : CubicState κ) : Prop :=
  Selection.Selected u.f u.n

/-- Keep the transport visible: a later block restriction needs the same
cover, not just the existence of a cover with a bounded length. -/
theorem selected_transport {κ : CubicFormat} {p : ℕ} (D : κ.Color → ℕ)
    (f : CubicForm κ D (Fin p)) (hf : CubicInv f) (hn : f ≠ 0) :
    ∃ (n : CubicLetter κ → ℕ) (M : Selection.Transport κ p D (fun c => n (c,0))),
      (∀ c, n (c,0) ≤ D c) ∧ Selection.Selected (M.map f) n ∧
      (∀ c, Antitone (fun j => n (c,j))) ∧
      (∀ c, ∑ j ∈ Finset.range (κ.mult c * p), n (c,j) = κ.mult c * p) ∧
      (∀ c j, κ.mult c * p ≤ j → n (c,j) = 0) ∧ CubicInv (M.map f) ∧ M.map f ≠ 0 := by
  obtain ⟨n,M,hD,hs⟩ := Selection.select f hn
  obtain ⟨w,hw,heq,_⟩ := id hs
  have hne : M.map f ≠ 0 := fun h => hw (congrFun h w)
  refine ⟨n,M,hD,hs,?_,?_,?_,M.inv hf,hne⟩
  · intro c i j hij
    rw [heq]
    change (univ.filter fun x => j < Selection.rows w c x).card ≤
      (univ.filter fun x => i < Selection.rows w c x).card
    exact card_le_card fun x hx => mem_filter.mpr
      ⟨mem_univ _,lt_of_le_of_lt hij (mem_filter.mp hx).2⟩
  · intro c
    rw [heq]
    exact Selection.heights_total w c
  · intro c j hj
    rw [heq]
    change (univ.filter fun x => j < Selection.rows w c x).card = 0
    apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr fun x _ => not_lt_of_ge ((Selection.rows_le w c x).trans hj)

/-- Selection for any invariant input, with both survival and annihilation transfer. -/
theorem cubic_select {κ : CubicFormat} {p : ℕ} (D : κ.Color → ℕ)
    (f : CubicForm κ D (Fin p)) (hf : CubicInv f) (hn : f ≠ 0) :
    ∃ u : CubicState κ, u.Selected ∧ u.p = p ∧ (∀ c, u.n (c, 0) ≤ D c) ∧
      (∀ r, CubicSurvives u.f r → CubicSurvives f r) ∧
      (∀ a : ℕ, (∀ S : Finset (Fin p), S.card = a + 1 → cubicProject S f = 0) →
        ∀ S : Finset (Fin u.p), S.card = a + 1 → cubicProject S u.f = 0) := by
  obtain ⟨n,M,hD,hs,hsort,htot,hout,hi,hne⟩ := selected_transport D f hf hn
  let u : CubicState κ := ⟨p,n,hsort,htot,hout,M.map f,hi,hne⟩
  refine ⟨u,hs,rfl,hD,fun _ => M.survives,?_⟩
  intro a hkill S hS
  change cubicProject S (M.map f) = 0
  rw [← M.project, hkill S hS, map_zero]

/-- Remaining positive-profile assertion. This includes the pencil realization and
the transfer from its nonzero principal minors to actual surviving tails. -/
def PencilLimit (κ : CubicFormat) (valid : CubicState κ → Prop)
    (value : (CubicLetter κ → ℝ) → ℝ → ℝ → CubicState κ → CubicState κ → ℝ) : Prop :=
  ∀ (u : ℕ → CubicState κ), (∀ j, valid (u j)) →
    Tendsto (fun j => (u j).p) atTop atTop →
    ∀ α : CubicLetter κ → ℝ, (∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i))) →
    (∃ i, 0 < α i) → ∀ q ρ : ℝ, 1 < q → 0 < ρ →
    Tendsto (fun L => ∑ i ∈ cubicHeadSet κ L, α i ^ q) atTop (𝓝 (ρ ^ q)) →
    let m : ℝ := Finset.univ.sup' (by
      cases κ <;> exact ⟨⟨0, by decide⟩, mem_univ _⟩) (fun c : κ.Color => α (c, 0))
    ∃ (φ : ℕ → ℕ) (T : ∀ L : ℕ, CubicCutoffPencil κ L), StrictMono φ ∧
      (∀ L, density (T L).S ≤
        (m : ℂ) • (1 : Matrix (cubicHeadSet κ L ⊕ (T L).Aux) (cubicHeadSet κ L ⊕ (T L).Aux) ℂ)) ∧
      (∀ i : CubicLetter κ, Tendsto (fun L => if h : i ∈ cubicHeadSet κ L then
        ((density (T L).S) (Sum.inl ⟨i, h⟩) (Sum.inl ⟨i, h⟩)).re else 0) atTop (𝓝 (α i))) ∧
      (∀ (L b : ℕ) (z : (T L).E → ℂ) (J : Finset (cubicHeadSet κ L ⊕ (T L).Aux)),
        1 ≤ b → J.card = 2 * b → (principal (pencil (T L).S z) J).det ≠ 0 →
        ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∃ S v,
          (u (φ j)).Tail S v ∧ valid v ∧ S.card = b ∧
          |value α ρ q (u (φ j)) v -
            ∑ x ∈ J, Sum.elim (fun i : cubicHeadSet κ L => cubicWeight α ρ q i.val)
              (fun _ => (0 : ℝ)) x| < δ) ∧
      ((∃ a : ℕ, 1 ≤ a ∧ ∀ j (S : Finset (Fin (u j).p)),
          S.card = a + 1 → cubicProject S (u j).f = 0) →
        Tendsto (fun L => ((density (T L).S).trace).re) atTop (𝓝 2))

/-- The version expressed in terms of actual potential drops. -/
abbrev PositiveLimit (κ : CubicFormat) (valid : CubicState κ → Prop) : Prop :=
  PencilLimit κ valid (fun _ _ q u v => u.R q - v.R q)

/-- Explicit representation-theoretic and quantum de Finetti interface for Sections 3-8
in cubic format `kappa`.
No field assumes any bound on `W_cubic`, `Pa_cubic`, `blockCost`, `polyF`, `thresholdL`,
`H_kappa`, or secant degrees; all matrix, prefix, Jensen, threshold, and budget-rank bounds
are proved unconditionally inside Lean. -/
structure CubicSpectralLimit (κ : CubicFormat) where
  valid : CubicState κ → Prop
  select : ∀ {p : ℕ} (D : κ.Color → ℕ) (f : CubicForm κ D (Fin p)), CubicInv f → f ≠ 0 →
    ∃ u : CubicState κ, valid u ∧ u.p = p ∧ (∀ c, u.n (c, 0) ≤ D c) ∧
      (∀ r, CubicSurvives u.f r → CubicSurvives f r) ∧
      (∀ a : ℕ, (∀ S : Finset (Fin p), S.card = a + 1 → cubicProject S f = 0) →
        ∀ S : Finset (Fin u.p), S.card = a + 1 → cubicProject S u.f = 0)
  limit : PositiveLimit κ valid

/-- Specializing the abstract deduction to the concrete finite selection theorem
leaves only the positive-profile assertion as an input. -/
def CubicSpectralLimit.ofSelected {κ : CubicFormat} (h : PositiveLimit κ CubicState.Selected) :
    CubicSpectralLimit κ where
  valid := CubicState.Selected
  select := cubic_select
  limit := h

end SpectralLimitInterface

section DeductionsFromSpectralLimit

variable {κ : CubicFormat}

private theorem color_univ_nonempty (κ : CubicFormat) : (univ : Finset κ.Color).Nonempty := by
  cases κ <;> exact ⟨⟨0, by decide⟩, mem_univ _⟩

/-- Limit profile properties and `l^q` radius `rho` for any convergent sequence of `CubicState`s. -/
private theorem cubic_limit_radius (u : ℕ → CubicState κ)
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    {α : CubicLetter κ → ℝ} (hc : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)))
    {q : ℝ} (hq : 1 < q) :
    (∀ i, 0 ≤ α i) ∧
    (∀ c : κ.Color, Antitone (fun j => α (c, j))) ∧
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (∀ i, α i ≤ ρ) ∧
      Tendsto (fun L => ∑ i ∈ cubicHeadSet κ L, α i ^ q) atTop (𝓝 (ρ ^ q)) := by
  have ha : ∀ i, α i ∈ Set.Icc (0 : ℝ) 3 := fun i =>
    isClosed_Icc.mem_of_tendsto (hc i) (Eventually.of_forall fun j => (u j).profile_mem i)
  have hnn : ∀ i, 0 ≤ α i := fun i => (ha i).1
  have hanti : ∀ c : κ.Color, Antitone (fun j => α (c, j)) := fun c j₁ j₂ hj =>
    le_of_tendsto_of_tendsto (hc (c, j₂)) (hc (c, j₁)) (Eventually.of_forall fun k =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr ((u k).sorted c hj)) (Nat.cast_nonneg _))
  let F (L : ℕ) := ∑ i ∈ cubicHeadSet κ L, α i ^ q
  have hpow_nn (i : CubicLetter κ) : 0 ≤ α i ^ q := Real.rpow_nonneg (hnn i) q
  have hmono : Monotone F := fun _ _ h =>
    sum_le_sum_of_subset_of_nonneg (cubicHead_mono h) fun i _ _ => hpow_nn i
  have hbdd : BddAbove (Set.range F) := by
    refine ⟨3 ^ q * 3, ?_⟩
    rintro _ ⟨L, rfl⟩
    have hterm : ∀ i ∈ cubicHeadSet κ L, α i ^ q ≤ 3 ^ (q - 1) * α i := fun i _ => by
      by_cases hz : α i = 0
      · simp [hz, Real.zero_rpow (show q ≠ 0 by linarith)]
      · have he : α i ^ q = α i ^ (q - 1) * α i := by
          rw [Real.rpow_sub_one hz, div_mul_cancel₀ _ hz]
        rw [he]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hnn i) (ha i).2 (by linarith)) (hnn i)
    have hsum_le : ∑ i ∈ cubicHeadSet κ L, α i ≤ 3 := by
      apply le_of_tendsto (tendsto_finsetSum (cubicHeadSet κ L) fun i _ => hc i)
      filter_upwards [hp.eventually (eventually_ge_atTop L),
        hp.eventually (eventually_gt_atTop 0)] with j hjL hj0
      have hsub : cubicHeadSet κ L ⊆ cubicHeadSet κ (3 * (u j).p) :=
        cubicHead_mono (by omega)
      refine (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => ((u j).profile_mem i).1).trans ?_
      simp only [CubicState.profile, ← Finset.sum_div, (u j).total_mass]
      have hp0 : (0 : ℝ) < (u j).p := by exact_mod_cast hj0
      rw [mul_div_cancel_right₀ _ hp0.ne']
    have h1 : F L ≤ 3 ^ (q - 1) * ∑ i ∈ cubicHeadSet κ L, α i := by
      rw [Finset.mul_sum]
      exact sum_le_sum hterm
    have h2 : (3 : ℝ) ^ (q - 1) * 3 = (3 : ℝ) ^ q := by
      rw [Real.rpow_sub_one (by norm_num : (3 : ℝ) ≠ 0), div_mul_cancel₀ _ (by norm_num)]
    calc
      F L ≤ 3 ^ (q - 1) * ∑ i ∈ cubicHeadSet κ L, α i := h1
      _ ≤ 3 ^ (q - 1) * 3 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 3 ^ q := h2
      _ ≤ 3 ^ q * 3 := by nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) q]
  have hsup_nn : 0 ≤ ⨆ L, F L :=
    (sum_nonneg (s := cubicHeadSet κ 0) fun i _ => hpow_nn i).trans (le_ciSup hbdd 0)
  have hq0 : 0 < q := by linarith
  refine ⟨hnn, hanti, (⨆ L, F L) ^ q⁻¹, by positivity, ?_, ?_⟩
  · intro i
    rw [← Real.rpow_le_rpow_iff (hnn i) (by positivity) hq0, Real.rpow_inv_rpow hsup_nn hq0.ne']
    exact (single_le_sum (s := cubicHeadSet κ (i.2 + 1)) (fun k _ => hpow_nn k)
      (by simp [cubicHeadSet] : i ∈ cubicHeadSet κ (i.2 + 1))).trans (le_ciSup hbdd _)
  · rw [Real.rpow_inv_rpow hsup_nn hq0.ne']
    exact tendsto_atTop_ciSup hmono hbdd

/-- Extraction of the uniform local step Eq. (18) from `CubicSpectralLimit` and our
unconditional `WeightedPrefix.weighted_prefix_ineq`. -/
theorem cubic_extraction (H : CubicSpectralLimit κ) {q η : ℝ} (hq : 1 < q) (hη : 0 < η) :
    ∃ p₀ : ℕ, ∀ s : CubicState κ, H.valid s → p₀ ≤ s.p →
      s.Finish η ∨ ∃ S v, s.Tail S v ∧ H.valid v ∧
        blockCost S.card ≤ s.R q - v.R q + η * (S.card : ℝ) := by
  by_contra! hbad
  choose v hv hp hno using hbad
  have hcomp := isCompact_univ_pi (fun _ : CubicLetter κ => isCompact_Icc (a := (0 : ℝ)) (b := 3))
  obtain ⟨α, _, ψ, hψ, hc⟩ := hcomp.tendsto_subseq
    (x := fun j => (v j).profile) (fun j i _ => (v j).profile_mem i)
  let u := v ∘ ψ
  have hvalid : ∀ j, H.valid (u j) := fun j => hv (ψ j)
  have htop : Tendsto (fun j => (u j).p) atTop atTop :=
    tendsto_atTop_mono (fun j => hp (ψ j)) hψ.tendsto_atTop
  have hlim : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)) :=
    tendsto_pi_nhds.mp hc
  obtain ⟨hnn, hanti, ρ, _, hcap_ρ, htρ⟩ := cubic_limit_radius u htop hlim hq
  by_cases hpos : ∃ i, 0 < α i
  · have hρ_pos : 0 < ρ := by obtain ⟨i, hi⟩ := hpos; exact hi.trans_le (hcap_ρ i)
    let m : ℝ := Finset.univ.sup' (color_univ_nonempty κ) (fun c : κ.Color => α (c, 0))
    have hm_pos : 0 < m := by
      obtain ⟨⟨c, k⟩, hck⟩ := hpos
      have h1 : α (c, k) ≤ α (c, 0) := hanti c (Nat.zero_le k)
      exact lt_of_lt_of_le hck (h1.trans (Finset.le_sup' (fun c : κ.Color => α (c, 0)) (mem_univ c)))
    have hm_le_ρ : m ≤ ρ := Finset.sup'_le _ _ fun c _ => hcap_ρ (c, 0)
    obtain ⟨φ, T, _, hcap_T, hdiag_T, htrans_T, _⟩ := H.limit u hvalid htop α hlim hpos q ρ hq hρ_pos htρ
    have hwp := cubic_weighted_profile hq hρ_pos hnn htρ
    -- Pick a cutoff `L₀` where `∑_{i ∈ head L₀} w_i α_i > ρ * (1 - η / 4)`.
    let ε₁ : ℝ := min (η / 4) (1 / 4)
    have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
    have hε₁_lt1 : ε₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨L₀, hL₀⟩ := (hwp.eventually (lt_mem_nhds
      (show ρ * (1 - ε₁) < ρ by nlinarith))).exists
    -- Pick `L >= L₀` where `∑_{i ∈ head L₀} w_i (D_L)_{ii} > ρ * (1 - 2 * ε₁)`!
    have hconv_L0 : Tendsto (fun L => ∑ i ∈ cubicHeadSet κ L₀,
        cubicWeight α ρ q i *
          (if h : i ∈ cubicHeadSet κ L then
            ((density (T L).S) (Sum.inl ⟨i, h⟩) (Sum.inl ⟨i, h⟩)).re else 0))
        atTop (𝓝 (∑ i ∈ cubicHeadSet κ L₀, cubicWeight α ρ q i * α i)) :=
      tendsto_finsetSum (cubicHeadSet κ L₀) fun i _ => (hdiag_T i).const_mul _
    obtain ⟨L, hLL₀, hL_sum⟩ := ((eventually_ge_atTop L₀).and
      (hconv_L0.eventually (lt_mem_nhds (show ρ * (1 - 2 * ε₁) <
        ∑ i ∈ cubicHeadSet κ L₀, cubicWeight α ρ q i * α i by nlinarith)))).exists
    -- Define weights on `cubicHeadSet κ L ⊕ (T L).Aux` (ordinary weights `w_i`, zero on Aux).
    let wExt : cubicHeadSet κ L ⊕ (T L).Aux → ℝ :=
      Sum.elim (fun i : cubicHeadSet κ L => cubicWeight α ρ q i.val) (fun _ => 0)
    have hwExt_nn : ∀ x, 0 ≤ wExt x := by
      rintro (i | a)
      · exact Real.rpow_nonneg (div_nonneg (hnn i.val) hρ_pos.le) _
      · exact le_rfl
    have hdiag_nn : ∀ x, 0 ≤ ((density (T L).S) x x).re := fun x => by
      unfold density
      rw [Matrix.sum_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun e _ => ?_
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun y _ => ?_
      simp only [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have htotal_w : ρ * (1 - 2 * ε₁) < ∑ x : cubicHeadSet κ L ⊕ (T L).Aux,
        wExt x * ((density (T L).S) x x).re := by
      rw [Fintype.sum_sum_type]
      simp only [wExt, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
      have hsub : cubicHeadSet κ L₀ ⊆ cubicHeadSet κ L := cubicHead_mono hLL₀
      have heq_sub : (∑ i ∈ cubicHeadSet κ L₀,
          cubicWeight α ρ q i *
            (if h : i ∈ cubicHeadSet κ L then
              ((density (T L).S) (Sum.inl ⟨i, h⟩) (Sum.inl ⟨i, h⟩)).re else 0)) ≤
          ∑ i : cubicHeadSet κ L,
            cubicWeight α ρ q i.val * ((density (T L).S) (Sum.inl i) (Sum.inl i)).re := by
        change _ ≤ ∑ i ∈ (cubicHeadSet κ L).attach,
          cubicWeight α ρ q i.val * ((density (T L).S) (Sum.inl i) (Sum.inl i)).re
        have hstep : (∑ i ∈ cubicHeadSet κ L₀,
            cubicWeight α ρ q i *
              (if h : i ∈ cubicHeadSet κ L then
                ((density (T L).S) (Sum.inl ⟨i, h⟩) (Sum.inl ⟨i, h⟩)).re else 0)) ≤
            ∑ i ∈ cubicHeadSet κ L,
              cubicWeight α ρ q i *
                (if h : i ∈ cubicHeadSet κ L then
                  ((density (T L).S) (Sum.inl ⟨i, h⟩) (Sum.inl ⟨i, h⟩)).re else 0) :=
          sum_le_sum_of_subset_of_nonneg hsub fun i hi_mem _ => by
            apply mul_nonneg (Real.rpow_nonneg (div_nonneg (hnn i) hρ_pos.le) _)
            rw [dite_eq_left hi_mem]
            exact hdiag_nn (Sum.inl ⟨i, hi_mem⟩)
        refine hstep.trans_eq ?_
        rw [← Finset.sum_attach (cubicHeadSet κ L)]
        refine sum_congr rfl fun i _ => ?_
        simp [i.property]
      exact lt_of_lt_of_le hL_sum heq_sub
    have hmaxRk_pos : 0 < maxRank (T L).S := by
      by_contra h0
      have hS0 : (T L).S = 0 := (maxRank_eq_zero_iff (T L).S).mp (by omega)
      have htr0 : (∑ x : cubicHeadSet κ L ⊕ (T L).Aux,
          wExt x * ((density (T L).S) x x).re) = 0 := by
        simp [hS0, density]
      have hpos_lhs : 0 < ρ * (1 - 2 * ε₁) := by
        have : 2 * ε₁ ≤ 1 / 2 := by linarith [min_le_right (η / 4) (1 / 4)]
        nlinarith
      linarith
    -- Apply `WeightedPrefix.weighted_prefix_ineq` to `(T L).S`!
    obtain ⟨z, J, b, hb_pos, hJcard, hdetJ, hpref⟩ :=
      weighted_prefix_ineq (T L).S m hm_pos (T L).skew (hcap_T L) hmaxRk_pos wExt hwExt_nn
    have hJ_lb : blockCost b - 2 * ε₁ < ∑ x ∈ J, wExt x := by
      have hbc_pos := blockCost_pos hb_pos
      have hbc_le1 := blockCost_le_one b
      have h1 : (blockCost b / m) * (ρ * (1 - 2 * ε₁)) < ∑ x ∈ J, wExt x :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left htotal_w (div_pos hbc_pos hm_pos)) hpref
      have h2 : blockCost b * (1 - 2 * ε₁) ≤ (blockCost b / m) * (ρ * (1 - 2 * ε₁)) := by
        have h12 : 0 ≤ 1 - 2 * ε₁ := by linarith [min_le_right (η / 4) (1 / 4)]
        have hρm : 1 ≤ ρ / m := (one_le_div hm_pos).mpr hm_le_ρ
        have heq : (blockCost b / m) * (ρ * (1 - 2 * ε₁)) =
            (ρ / m) * (blockCost b * (1 - 2 * ε₁)) := by ring
        rw [heq]
        nlinarith [mul_nonneg hbc_pos.le h12]
      have h3 : blockCost b - 2 * ε₁ ≤ blockCost b * (1 - 2 * ε₁) := by nlinarith
      linarith
    -- Transfer the Pfaffian minor to an actual surviving block `S` of size `b`!
    let δ : ℝ := η / 2
    obtain ⟨j, S, y, htail, hvy, hScard, happrox⟩ :=
      (htrans_T L b z J hb_pos hJcard hdetJ δ (by positivity)).exists
    have hlt := (hno (ψ (φ j))).2 S y htail hvy
    have hdiff := (abs_lt.mp happrox).1
    have h2ε : 2 * ε₁ ≤ η / 2 := by linarith [min_le_left (η / 4) (1 / 4)]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
    have hηb : η ≤ η * (b : ℝ) := by nlinarith
    change (u (φ j)).R q - y.R q + η * (S.card : ℝ) < blockCost S.card at hlt
    rw [hScard] at hlt
    dsimp only [δ] at hdiff
    linarith only [hlt, hdiff, hJ_lb, h2ε, hηb]
  · push Not at hpos
    have hz : ∀ i, α i = 0 := fun i => le_antisymm (hpos i) (hnn i)
    obtain ⟨j,hj⟩ := (cubic_smallHeight_finish u htop
      (fun c => by rw [← hz (c, 0)]; exact hlim (c, 0)) hη).exists
    exact (hno (ψ j)).1 hj

/-- Polygonal potential bound Eq. (19) for `W_cubic kappa`, deduced from `CubicSpectralLimit`. -/
theorem polygonalBound_of_spectralLimit (H : CubicSpectralLimit κ) :
    PolygonalBound (W_cubic κ) := by
  intro q hq η hη
  obtain ⟨p₀, hp₀⟩ := cubic_extraction H hq hη
  refine ⟨p₀, fun p d hp1 => ?_⟩
  rcases Nat.eq_zero_or_pos (W_cubic κ p d) with hW0 | hWpos
  · exact ⟨0, by omega, Nat.zero_le p, fun h => (by omega), fun h => (by omega)⟩
  · -- Pick a worst-case form `f` witnessing `¬ CubicCovers κ p d (W_cubic κ p d - 1)`.
    have hnot : ¬ CubicCovers κ p d (W_cubic κ p d - 1) := fun hcov => by
      have hle := W_cubic_le hcov
      omega
    unfold CubicCovers at hnot
    push Not at hnot
    obtain ⟨D, hD, f, hf, hne, hnosurv⟩ := hnot
    obtain ⟨s, hs, hsp, hsD, hslift, _⟩ := H.select D f hf hne
    obtain ⟨L, hL, hLne, hLle, hLpos, hLpoly⟩ := s.telescope_polyF H.valid hη hq hp₀ hs
    have hWle : W_cubic κ p d ≤ L.length := by
      by_contra hlt
      push Not at hlt
      exact hnosurv (hslift (W_cubic κ p d - 1) ⟨L, hL, by omega, hLne⟩)
    have hcap := s.cap (d := d) (fun c => (hsD c).trans (hD c)) hq
    have hLle' : L.length ≤ p := by rw [← hsp]; exact hLle
    have hLpos' : 1 ≤ L.length := hLpos (by rw [hsp]; exact hp1)
    have hLpoly' : 1 ≤ L.length →
        (L.length : ℝ) * polyF ((p : ℝ) / (L.length : ℝ)) ≤ s.R q + η * (p : ℝ) + (p₀ : ℝ) := by
      rw [← hsp]; exact hLpoly
    rw [hsp] at hcap
    refine ⟨L.length, hWle, hLle', fun _ => hLpos', fun h1 => (hLpoly' h1).trans ?_⟩
    linarith only [hcap]

/-- Section 8 upper bound for fixed directional budgets across all three cubic formats:
`limsup_{d -> infty} Pa_cubic kappa a d / d <= H_kappa kappa a / 2`. -/
theorem Pa_cubic_limsup_le (H : CubicSpectralLimit κ) {a : ℕ} (ha : 1 ≤ a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (Pa_cubic κ a d : ℝ) ≤ ((H_kappa κ a : ℝ) / 2 + ε) * (d : ℝ) := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  choose d hd_ge hd_bad using frequently_atTop.mp hnot
  have hd_gt (k : ℕ) : ((H_kappa κ a : ℝ) / 2 + ε) * (d k : ℝ) < (Pa_cubic κ a (d k) : ℝ) :=
    not_le.mp (hd_bad k)
  have hselect : ∀ k : ℕ, ∃ u : CubicState κ, H.valid u ∧ u.p = Pa_cubic κ a (d k) ∧
      (∀ c, u.n (c, 0) ≤ d k) ∧
      (∀ S : Finset (Fin u.p), S.card = a + 1 → cubicProject S u.f = 0) := by
    intro k
    obtain ⟨P, hPne, hPhom, hPbud⟩ := Pa_cubic_spec κ a (d k)
    obtain ⟨f, hf, he⟩ := cubic_polarization P hPhom
    have hfne : f ≠ 0 := by
      intro h0
      apply hPne
      exact MvPolynomial.funext fun x => by rw [← he, h0]; simp [cubicDiag]
    have hkill : ∀ S : Finset (Fin (Pa_cubic κ a (d k))), S.card = a + 1 → cubicProject S f = 0 :=
      fun S hS => cubicProject_eq_zero_of_cubicBudget hPhom hPbud hf he S hS
    obtain ⟨u, hvu, hup, hun, _, hukill⟩ := H.select (balancedDim κ (d k)) f hf hfne
    exact ⟨u, hvu, hup, hun, hukill a hkill⟩
  choose u hv_u hp_u hn_u hkill_u using hselect
  have hcomp := isCompact_univ_pi (fun _ : CubicLetter κ => isCompact_Icc (a := (0 : ℝ)) (b := 3))
  obtain ⟨α, _, ψ, hψ, hc⟩ := hcomp.tendsto_subseq
    (x := fun k => (u k).profile) (fun k i _ => (u k).profile_mem i)
  let u' := u ∘ ψ
  have hvalid : ∀ k, H.valid (u' k) := fun k => hv_u (ψ k)
  have hlim : ∀ i, Tendsto (fun k => (u' k).profile i) atTop (𝓝 (α i)) :=
    tendsto_pi_nhds.mp hc
  have hptop : Tendsto (fun k => (u' k).p) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have hcoeff_pos : (0 : ℝ) < (H_kappa κ a : ℝ) / 2 + ε := by positivity
    obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) / ((H_kappa κ a : ℝ) / 2 + ε))
    refine ⟨K, fun k hk => ?_⟩
    have hdk : K ≤ d (ψ k) := hk.trans ((hψ.id_le k).trans (hd_ge (ψ k)))
    have h1 : (M : ℝ) < ((H_kappa κ a : ℝ) / 2 + ε) * (d (ψ k) : ℝ) := by
      have h2 : (M : ℝ) / ((H_kappa κ a : ℝ) / 2 + ε) < (d (ψ k) : ℝ) :=
        hK.trans_le (by exact_mod_cast hdk)
      rwa [div_lt_iff₀ hcoeff_pos, mul_comm] at h2
    have h3 : (M : ℝ) < ((u' k).p : ℝ) := by
      change (M : ℝ) < ((u (ψ k)).p : ℝ)
      rw [hp_u (ψ k)]
      linarith [hd_gt (ψ k)]
    exact_mod_cast h3.le
  obtain ⟨hnn, _, ρ, _, hcap_ρ, htρ⟩ := cubic_limit_radius u' hptop hlim (q := 2) (by norm_num)
  -- `∃ i, 0 < α i` follows from `smallHeight` + `hkill_u`!
  have hpos : ∃ i, 0 < α i := by
    by_contra! hall
    have hz : ∀ i, α i = 0 := fun i => le_antisymm (hall i) (hnn i)
    obtain ⟨k, S, hScard, hSne⟩ :=
      (cubic_smallHeight u' hptop (fun c => by rw [← hz (c, 0)]; exact hlim (c, 0))
        (a + 1) (by omega)).exists
    exact hSne (hkill_u (ψ k) S hScard)
  have hρ_pos : 0 < ρ := by obtain ⟨i, hi⟩ := hpos; exact hi.trans_le (hcap_ρ i)
  let m : ℝ := Finset.univ.sup' (color_univ_nonempty κ) (fun c : κ.Color => α (c, 0))
  obtain ⟨φ, T, _, hcap_T, _, htrans_T, htr_T⟩ :=
    H.limit u' hvalid hptop α hlim hpos 2 ρ (by norm_num) hρ_pos htρ
  have htr2 : Tendsto (fun L => ((density (T L).S).trace).re) atTop (𝓝 2) :=
    htr_T ⟨a, ha, fun k => hkill_u (ψ k)⟩
  -- Prove inside Lean that `maxRank (T L).S <= 2 * a` for every `L` (by absorption + spectral transfer)!
  have hmaxRk_le : ∀ L : ℕ, maxRank (T L).S ≤ 2 * a := by
    intro L
    by_contra hgt
    push Not at hgt
    obtain ⟨z, hz⟩ := exists_pencil_maxRank (T L).S
    have hskew_z : (pencil (T L).S z)ᵀ = -pencil (T L).S z := by
      simp [pencil, transpose_sum, (T L).skew, sum_neg_distrib]
    obtain ⟨J, _, heJ, hcJ, _, _⟩ := greedy_rows (pencil (T L).S z) (fun _ => 0) 0
      (fun _ => by simp) univ (fun _ => 0) (fun _ _ => le_rfl)
    obtain ⟨hdetJ, hevenJ⟩ := principal_invertible (pencil (T L).S z) hskew_z J heJ hcJ
    have hJ_rk : J.card = maxRank (T L).S := by
      rw [← hz, hcJ, ← row_rank, row_rank, rowSpace, coe_univ, Set.image_univ,
        ← finrank_span_range_row]
    obtain ⟨b, hb_eq⟩ := hevenJ
    have hb_card : J.card = 2 * b := by omega
    have hb_gt : a + 1 ≤ b := by omega
    obtain ⟨k, S, _, htail, _, hScard, _⟩ :=
      (htrans_T L b z J (by omega) hb_card hdetJ 1 one_pos).exists
    obtain ⟨U, hUS, hUcard⟩ := Finset.exists_subset_card_eq (show a + 1 ≤ S.card by omega)
    have hzero : cubicProject S (u' (φ k)).f = 0 := by
      dsimp only [u', Function.comp_apply]
      rw [← cubicProject_absorb hUS, hkill_u (ψ (φ k)) U hUcard, cubicProject_zero]
    exact htail.2.1 hzero
  -- Apply Frobenius compression-rank bound Eq. (4) to get `2 <= m * H_kappa κ a`!
  have hm_nn : 0 ≤ m := by
    obtain ⟨c, hc⟩ := color_univ_nonempty κ
    exact (hnn (c, 0)).trans (Finset.le_sup' (fun c : κ.Color => α (c, 0)) hc)
  have htr_le : ∀ L : ℕ, ((density (T L).S).trace).re ≤ m * (H_kappa κ a : ℝ) := fun L => by
    have hdual := skew_dual_cap (T L).S m (T L).skew (hcap_T L)
    have hfrob := frobenius_compRank_bound (T L).S m (hcap_T L) hdual
    have hcomp := cubicCutoff_compRank_le_H_kappa (T L) (hmaxRk_le L)
    exact hfrob.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcomp) hm_nn)
  have h2le : (2 : ℝ) ≤ m * (H_kappa κ a : ℝ) := le_of_tendsto htr2 (Eventually.of_forall htr_le)
  -- Meanwhile `m <= 1 / (H_kappa κ a / 2 + ε)`, contradiction!
  have hm_ub : m ≤ 1 / ((H_kappa κ a : ℝ) / 2 + ε) := by
    refine Finset.sup'_le _ _ fun c _ => ?_
    apply le_of_tendsto (hlim (c, 0))
    filter_upwards [hptop.eventually (eventually_gt_atTop 0)] with k hk0
    unfold CubicState.profile
    have h1 : ((u' k).n (c, 0) : ℝ) ≤ (d (ψ k) : ℝ) := by exact_mod_cast hn_u (ψ k) c
    have h2 : ((H_kappa κ a : ℝ) / 2 + ε) * (d (ψ k) : ℝ) < ((u' k).p : ℝ) := by
      change _ < ((u (ψ k)).p : ℝ); rw [hp_u]; exact hd_gt (ψ k)
    have hpos_p : (0 : ℝ) < (u' k).p := by exact_mod_cast hk0
    have hcoeff : (0 : ℝ) < (H_kappa κ a : ℝ) / 2 + ε := by positivity
    rw [div_le_div_iff₀ hpos_p hcoeff]
    nlinarith
  have hcoeff : (0 : ℝ) < (H_kappa κ a : ℝ) / 2 + ε := by positivity
  have hprod : m * (H_kappa κ a : ℝ) ≤ (H_kappa κ a : ℝ) / ((H_kappa κ a : ℝ) / 2 + ε) := by
    calc
      m * (H_kappa κ a : ℝ) ≤ (1 / ((H_kappa κ a : ℝ) / 2 + ε)) * (H_kappa κ a : ℝ) :=
        mul_le_mul_of_nonneg_right hm_ub (Nat.cast_nonneg _)
      _ = (H_kappa κ a : ℝ) / ((H_kappa κ a : ℝ) / 2 + ε) := by ring
  have hlt2 : (H_kappa κ a : ℝ) / ((H_kappa κ a : ℝ) / 2 + ε) < 2 := by
    rw [div_lt_iff₀ hcoeff]; linarith
  linarith

end DeductionsFromSpectralLimit

section MainTheorems

/-- **Unconditional linear scaling below twice the dimension** (part of Theorem A):
for every cubic format `kappa in {(3), (2,1), (1,1,1)}` and every `0 < c < 2`,
`floor(c*d) + 1 <= alpha_{floor(c*d)} <= M * d` eventually for all large `d`. -/
theorem cubic_alpha_theta_below_two (κ : CubicFormat) {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    ∃ M : ℕ, ∀ᶠ d : ℕ in atTop,
      ((⌊c * (d : ℝ)⌋₊ : ℕ) : WithTop ℕ) < alphaDeg κ d ⌊c * (d : ℝ)⌋₊ ∧
      alphaDeg κ d ⌊c * (d : ℝ)⌋₊ ≤ ((M * d : ℕ) : WithTop ℕ) := by
  obtain ⟨M, hM⟩ := cubic_below_two_construction κ hc0 hc2
  refine ⟨M, ?_⟩
  filter_upwards [hM] with d ⟨p, hpM, hEq⟩
  refine ⟨lt_alphaDeg_iff.mpr fun q hq => cubic_elementary κ (balancedDim κ d) hq, ?_⟩
  have hle : alphaDeg κ d ⌊c * (d : ℝ)⌋₊ ≤ (p : WithTop ℕ) := sInf_le ⟨p, rfl, hEq⟩
  exact hle.trans (WithTop.coe_le_coe.mpr hpM)

/-- **Strict jump above 3/2** (Section 9): for every cubic format `kappa` and every `c > 3/2`,
`alpha_{floor(c*d)} > floor(c*d) + 1` for all sufficiently large `d`. -/
theorem cubic_alpha_gt_succ_above_three_halves {κ : CubicFormat} (H : CubicSpectralLimit κ)
    {c : ℝ} (hc : 3 / 2 < c) :
    ∀ᶠ d : ℕ in atTop,
      ((⌊c * (d : ℝ)⌋₊ + 1 : ℕ) : WithTop ℕ) < alphaDeg κ d ⌊c * (d : ℝ)⌋₊ := by
  let ε : ℝ := (c - 3 / 2) / 2
  have hε : 0 < ε := by unfold ε; linarith
  have hup := Pa_cubic_limsup_le H (a := 1) le_rfl hε
  rw [H_kappa_one] at hup
  filter_upwards [hup, eventually_ge_atTop 1] with d hPa hd1
  have hge : ((⌊c * (d : ℝ)⌋₊ : ℕ) : WithTop ℕ) < alphaDeg κ d ⌊c * (d : ℝ)⌋₊ :=
    lt_alphaDeg_iff.mpr fun p hp => cubic_elementary κ (balancedDim κ d) hp
  have hge1 : ((⌊c * (d : ℝ)⌋₊ + 1 : ℕ) : WithTop ℕ) ≤ alphaDeg κ d ⌊c * (d : ℝ)⌋₊ := by
    cases h : alphaDeg κ d ⌊c * (d : ℝ)⌋₊ with
    | top => exact le_top
    | coe m =>
      rw [h] at hge
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hge))
  have hne : alphaDeg κ d ⌊c * (d : ℝ)⌋₊ ≠ ((⌊c * (d : ℝ)⌋₊ + 1 : ℕ) : WithTop ℕ) := by
    rw [ne_eq, alphaDeg_eq_succ_iff_Pa_cubic]
    intro hle
    have hfl : c * (d : ℝ) - 1 < (⌊c * (d : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (c * (d : ℝ)); linarith
    have hleR : ((⌊c * (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (Pa_cubic κ 1 d : ℝ) := by exact_mod_cast hle
    push_cast at hleR
    norm_num at hPa
    dsimp only [ε] at hPa
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    nlinarith
  exact lt_of_le_of_ne hge1 hne.symm

/-- **Theorem A (complete assembly)** for any cubic format `kappa in {(3), (2,1), (1,1,1)}`
from `CubicSpectralLimit kappa`:
1. Uniform threshold Eq. (1): `CubicThreshold (W_cubic kappa)` with `thresholdL K < 2`.
2. Quantitative inversion: for every `K > 0` and `c > thresholdL K`, eventually
   `alphaDeg kappa d floor(c*d) > floor(K*d)`.
3. Explicit `liminf` lower bounds:
   - `3/2 <= c <= 5/3` and `0 < K < 21*c - 30` -> eventually `alphaDeg > floor(K*d)`;
   - `5/3 <= c < 2` and `0 < K < c / (2 - c)` -> eventually `alphaDeg > floor(K*d)`.
4. Endpoint divergence: whenever `liminf r(d)/d >= 2`, `alphaDeg kappa d (r d) / d -> infty`.
5. Linear scaling `Theta_c(d)` for `0 < c < 2` (unconditional).
6. Exact range `alpha_{floor(c*d)} = floor(c*d) + 1` for `0 < c < 3/2` (unconditional)
   and strict jump `alpha_{floor(c*d)} > floor(c*d) + 1` for `c > 3/2`. -/
theorem theorem_A (κ : CubicFormat) (H : CubicSpectralLimit κ) :
    CubicThreshold (W_cubic κ) ∧
    (∀ K c : ℝ, 0 < K → thresholdL K < c →
      ∀ᶠ d : ℕ in atTop, ((⌊K * (d : ℝ)⌋₊ : ℕ) : WithTop ℕ) < alphaDeg κ d ⌊c * (d : ℝ)⌋₊) ∧
    (∀ c K : ℝ, 3 / 2 ≤ c → c ≤ 5 / 3 → 0 < K → K < 21 * c - 30 →
      ∀ᶠ d : ℕ in atTop, ((⌊K * (d : ℝ)⌋₊ : ℕ) : WithTop ℕ) < alphaDeg κ d ⌊c * (d : ℝ)⌋₊) ∧
    (∀ c K : ℝ, 5 / 3 ≤ c → c < 2 → 0 < K → K < c / (2 - c) →
      ∀ᶠ d : ℕ in atTop, ((⌊K * (d : ℝ)⌋₊ : ℕ) : WithTop ℕ) < alphaDeg κ d ⌊c * (d : ℝ)⌋₊) ∧
    (∀ r : ℕ → ℕ, (∀ c : ℝ, c < 2 → ∀ᶠ d : ℕ in atTop, c * (d : ℝ) ≤ (r d : ℝ)) →
      ∀ K : ℝ, 0 < K →
        ∀ᶠ d : ℕ in atTop, ((⌊K * (d : ℝ)⌋₊ : ℕ) : WithTop ℕ) < alphaDeg κ d (r d)) ∧
    (∀ c : ℝ, 0 < c → c < 2 → ∃ M : ℕ, ∀ᶠ d : ℕ in atTop,
      ((⌊c * (d : ℝ)⌋₊ : ℕ) : WithTop ℕ) < alphaDeg κ d ⌊c * (d : ℝ)⌋₊ ∧
      alphaDeg κ d ⌊c * (d : ℝ)⌋₊ ≤ ((M * d : ℕ) : WithTop ℕ)) ∧
    (∀ c : ℝ, 0 < c → c < 3 / 2 →
      ∀ᶠ d : ℕ in atTop, alphaDeg κ d ⌊c * (d : ℝ)⌋₊ = ((⌊c * (d : ℝ)⌋₊ + 1 : ℕ) : WithTop ℕ)) ∧
    (∀ c : ℝ, 3 / 2 < c →
      ∀ᶠ d : ℕ in atTop, ((⌊c * (d : ℝ)⌋₊ + 1 : ℕ) : WithTop ℕ) < alphaDeg κ d ⌊c * (d : ℝ)⌋₊) := by
  have hT : CubicThreshold (W_cubic κ) :=
    polygonal_to_threshold (W_cubic_zero κ) (polygonalBound_of_spectralLimit H)
  have hinv : ∀ K c : ℝ, 0 < K → thresholdL K < c →
      ∀ᶠ d : ℕ in atTop, ((⌊K * (d : ℝ)⌋₊ : ℕ) : WithTop ℕ) < alphaDeg κ d ⌊c * (d : ℝ)⌋₊ := by
    intro K c hK hLc
    filter_upwards [inversion_eventually hT hK hLc] with d hd
    refine lt_alphaDeg_iff.mpr fun p hp => W_cubic_no_equation (fun _ => le_rfl) (hd p ?_)
    exact (Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity))
  refine ⟨hT, hinv,
    fun c K hc1 hc2 hK0 hK => hinv K c hK0 (thresholdL_lt_of_mid hc1 hc2 hK0 hK),
    fun c K hc1 hc2 hK0 hK => hinv K c hK0 (thresholdL_lt_of_high hc1 hc2 hK0 hK),
    ?_,
    fun c hc0 hc2 => cubic_alpha_theta_below_two κ hc0 hc2,
    fun c hc0 hc => cubic_alpha_exact_below_three_halves κ hc0 hc,
    fun c hc => cubic_alpha_gt_succ_above_three_halves H hc⟩
  intro r hr K hK
  filter_upwards [endpoint_eventually hT hr hK] with d hd
  refine lt_alphaDeg_iff.mpr fun p hp => W_cubic_no_equation (fun _ => le_rfl) (hd p ?_)
  exact (Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity))

/-- **Theorem B (complete assembly)** for any cubic format `kappa in {(3), (2,1), (1,1,1)}`:
combines our unconditional Section 9 lower bound `Pa_cubic_liminf_ge` and finite reduction
`exists_reduced_H_kappa_maximizer` with the Section 8 upper bound `Pa_cubic_limsup_le`
to prove Eq. (3):
- `lim_{d -> infty} Pa_cubic kappa a d / d = H_kappa kappa a / 2` for every `a >= 1`,
- `3*a <= H_kappa kappa a <= 4*a - min(a, 2)`,
- `H_kappa kappa 1 = 3` (limit `3/2`), `H_kappa kappa 2 = 6` (limit `3`),
- `Pa_cubic kappa 0 d = 0` (budget zero gives constants),
- finite-size attainment with `n <= 8*a - 2` and `l <= n.choose 2`. -/
theorem theorem_B (κ : CubicFormat) (H : CubicSpectralLimit κ) :
    (∀ a : ℕ, 1 ≤ a →
      Tendsto (fun d : ℕ => (Pa_cubic κ a d : ℝ) / (d : ℝ)) atTop (𝓝 ((H_kappa κ a : ℝ) / 2)) ∧
      3 * a ≤ H_kappa κ a ∧ H_kappa κ a ≤ 4 * a - min a 2 ∧
      ∃ P : AdmissibleSkewPencil κ,
        maxRank P.S ≤ 2 * a ∧ compRank P.S = H_kappa κ a ∧
        P.n ≤ 8 * a - 2 ∧ P.l ≤ P.n.choose 2) ∧
    (Tendsto (fun d : ℕ => (Pa_cubic κ 1 d : ℝ) / (d : ℝ)) atTop (𝓝 (3 / 2))) ∧
    (Tendsto (fun d : ℕ => (Pa_cubic κ 2 d : ℝ) / (d : ℝ)) atTop (𝓝 3)) ∧
    (∀ d : ℕ, Pa_cubic κ 0 d = 0) := by
  have hlim : ∀ a : ℕ, 1 ≤ a →
      Tendsto (fun d : ℕ => (Pa_cubic κ a d : ℝ) / (d : ℝ)) atTop (𝓝 ((H_kappa κ a : ℝ) / 2)) := by
    intro a ha
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlo := Pa_cubic_liminf_ge κ ha (show 0 < ε / 2 by positivity)
    have hhi := Pa_cubic_limsup_le H ha (show 0 < ε / 2 by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hlo.and hhi).and (eventually_ge_atTop 1))
    refine ⟨N, fun d hd => ?_⟩
    obtain ⟨⟨h1, h2⟩, hd1⟩ := hN d hd
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [Real.dist_eq, abs_lt]
    constructor
    · have := (div_le_div_iff_of_pos_right hd_pos).mpr h1
      rw [mul_div_cancel_right₀ _ hd_pos.ne'] at this
      linarith
    · have := (div_le_div_iff_of_pos_right hd_pos).mpr h2
      rw [mul_div_cancel_right₀ _ hd_pos.ne'] at this
      linarith
  refine ⟨fun a ha => ⟨hlim a ha, (H_kappa_bounds κ a).1, (H_kappa_bounds κ a).2,
    exists_reduced_H_kappa_maximizer κ ha⟩, ?_, ?_, Pa_cubic_zero κ⟩
  · simpa [H_kappa_one] using hlim 1 le_rfl
  · have h2 := hlim 2 (by omega)
    rw [H_kappa_two] at h2
    norm_num at h2
    exact h2

end MainTheorems

end SecantCubic
