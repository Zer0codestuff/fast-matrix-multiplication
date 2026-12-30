import SecantEndpoint.Envelopes
import SecantThreshold.Strassen
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Full border apolarity versus restricted necessary-condition tests (Section 8)

Unconditional Lean 4 formalization of Section 8 of
`three-factor-secant-endpoint-and-compression-rank`:
- Elementary dimension bound for three-factor secant varieties:
  whenever `1 <= d`, `1 <= r`, and `r * (3 * d - 2) < d^3`, there exists a nonzero
  homogeneous polynomial vanishing on `sigma_r`, hence `sigma_r` is strictly
  smaller than the ambient tensor space (`exists T, T notin sigma_r`).
- Filling rank lower bound `d^3 <= fillingRank d * (3 * d - 2)` for `d >= 2`,
  and the `d = 3` exception `5 <= fillingRank 3` via the `9 x 9` Strassen
  exterior flattening (`SecantThreshold.G 3`).
- Impossibility of any linear universal upper threshold for full border apolarity
  (Buczynska-Buczynski equivalence `exists I in Slip_r, I <= Ann(T) <-> T in sigma_r`).
- Strict separation between full border apolarity and restricted low-degree
  necessary-condition tests (using Theorem 1 at `r = 2 * d`), plus an explicit
  nonsaturated homogeneous ideal witness showing saturation strictly narrows
  candidate ideals.
-/

noncomputable section
namespace SecantEndpoint
open SecantDegree SecantThreshold Finset Module MvPolynomial Filter
open scoped Classical

section ElementaryDimensionBound

/-- Affine chart variables for the dense open locus `z_0 = 1`, `v_{t, i, 0} = 1`
in `secantMap (cube d) r`: total count `(r - 1) + 3 * r * (d - 1) = r * (3 * d - 2) - 1`. -/
abbrev ChartVar (r d : ℕ) := Fin (r - 1) ⊕ (Fin r × Fin 3 × Fin (d - 1))

theorem card_chartVar {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    Fintype.card (ChartVar r d) = r * (3 * d - 2) - 1 := by
  simp only [ChartVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 : 2 ≤ 3 * d := by omega
  have h2 : r * (3 * d - 2) = 3 * r * d - 2 * r := by
    rw [Nat.mul_sub_left_distrib]; ring_nf
  have h3 : r * (3 * (d - 1)) = 3 * r * d - 3 * r := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; ring_nf
  have h4 : 3 * r ≤ 3 * r * d := Nat.le_mul_of_pos_right _ hd
  omega

private def zChart {r d : ℕ} (t : Fin r) : MvPolynomial (ChartVar r d) ℂ :=
  if h : t.val = 0 then 1 else X (Sum.inl ⟨t.val - 1, by omega⟩)

private def vChart {r d : ℕ} (t : Fin r) (i : Fin 3) (j : Fin d) :
    MvPolynomial (ChartVar r d) ℂ :=
  if h : j.val = 0 then 1 else X (Sum.inr (t, i, ⟨j.val - 1, by omega⟩))

private def chartEntry (r d : ℕ) (a : BasisIdx (cube d)) : MvPolynomial (ChartVar r d) ℂ :=
  ∑ t : Fin r, zChart t * ∏ i : Fin 3, vChart t i (a i)

private theorem totalDegree_zChart {r d : ℕ} (t : Fin r) :
    (zChart (d := d) t).totalDegree ≤ 1 := by
  unfold zChart
  split_ifs
  · simp
  · exact (totalDegree_X _).le

private theorem totalDegree_vChart {r d : ℕ} (t : Fin r) (i : Fin 3) (j : Fin d) :
    (vChart (r := r) t i j).totalDegree ≤ 1 := by
  unfold vChart
  split_ifs
  · simp
  · exact (totalDegree_X _).le

private theorem totalDegree_chartEntry (r d : ℕ) (a : BasisIdx (cube d)) :
    (chartEntry r d a).totalDegree ≤ 4 := by
  unfold chartEntry
  apply totalDegree_finsetSum_le
  intro t _
  refine (totalDegree_mul _ _).trans ?_
  have hprod : (∏ i : Fin 3, vChart (r := r) t i (a i)).totalDegree ≤ 3 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i : Fin 3, (vChart (r := r) t i (a i)).totalDegree
        ≤ ∑ _i : Fin 3, 1 := Finset.sum_le_sum fun i _ => totalDegree_vChart t i (a i)
      _ = 3 := by simp
  have hz := totalDegree_zChart (d := d) t
  omega

private theorem totalDegree_aeval_chartEntry {r d D : ℕ}
    (s : _root_.Sym (BasisIdx (cube d)) D) :
    (aeval (chartEntry r d) (monomial (Multiset.toFinsupp s.val) (1 : ℂ))).totalDegree ≤ 4 * D := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hle : ∀ a ∈ (Multiset.toFinsupp s.val).support,
      (chartEntry r d a ^ (Multiset.toFinsupp s.val) a).totalDegree ≤
        (Multiset.toFinsupp s.val) a * 4 := fun a _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_chartEntry r d a))
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.sum_mul, mul_comm]
  apply Nat.mul_le_mul_left
  have hsum : ∑ a ∈ (Multiset.toFinsupp s.val).support, (Multiset.toFinsupp s.val) a = D := by
    have h1 : (Multiset.toFinsupp s.val).sum (fun _ k => k) = s.val.card := by
      simp [Finsupp.sum]
    rw [s.property] at h1
    exact h1
  exact hsum.le

private theorem pow_le_factorial_mul_choose (D M : ℕ) :
    D ^ M ≤ M.factorial * (D + M).choose M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hmul : (D + M + 1).choose (M + 1) * (M + 1) = (D + M + 1) * (D + M).choose M := by
      have h := Nat.add_one_mul_choose_eq (D + M) M
      omega
    have hfac : (M + 1).factorial = (M + 1) * M.factorial := Nat.factorial_succ M
    rw [pow_succ, hfac, show D + (M + 1) = D + M + 1 by omega]
    calc D ^ M * D
        ≤ (M.factorial * (D + M).choose M) * (D + M + 1) :=
          Nat.mul_le_mul ih (by omega)
      _ = M.factorial * ((D + M + 1) * (D + M).choose M) := by ring
      _ = M.factorial * ((D + M + 1).choose (M + 1) * (M + 1)) := by rw [← hmul]
      _ = (M + 1) * M.factorial * (D + M + 1).choose (M + 1) := by ring

private theorem exists_degree_dim_gap {N M : ℕ} (hNM : N < M) :
    ∃ D : ℕ, 1 ≤ D ∧ (4 * D + 1) ^ N < (D + M).choose M := by
  let D : ℕ := M.factorial * 5 ^ N + 1
  have hD1 : 1 ≤ D := by omega
  refine ⟨D, hD1, ?_⟩
  have h5 : (4 * D + 1) ^ N ≤ (5 * D) ^ N := Nat.pow_le_pow_left (by omega) N
  have hmul : (5 * D) ^ N = 5 ^ N * D ^ N := Nat.mul_pow 5 D N
  have hM : N + 1 ≤ M := hNM
  have hpow : D * D ^ N ≤ D ^ M := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hD1 hM
  have hfac_pos : 0 < M.factorial := Nat.factorial_pos M
  have hstrict : M.factorial * (4 * D + 1) ^ N < M.factorial * (D + M).choose M := by
    calc M.factorial * (4 * D + 1) ^ N
        ≤ M.factorial * (5 ^ N * D ^ N) := Nat.mul_le_mul_left _ (h5.trans_eq hmul)
      _ = (M.factorial * 5 ^ N) * D ^ N := by ring
      _ < D * D ^ N := by
          have hDN : 0 < D ^ N := Nat.pow_pos hD1
          exact Nat.mul_lt_mul_of_pos_right (by omega) hDN
      _ ≤ D ^ M := hpow
      _ ≤ M.factorial * (D + M).choose M := pow_le_factorial_mul_choose D M
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- Elementary dimension bound for three-factor secant varieties:
whenever `r * (3 * d - 2) < d^3`, there exists a nonzero homogeneous polynomial
of positive degree vanishing on `secant (cube d) r`, hence `sigma_r` does not fill. -/
theorem secant_equation_of_dim_lt {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hdim : r * (3 * d - 2) < d ^ 3) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ P : Poly (cube d), P ≠ 0 ∧ Equation (cube d) r D P := by
  have hd3_pos : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd
  let M : ℕ := d ^ 3 - 1
  let N : ℕ := Fintype.card (ChartVar r d)
  have hN : N = r * (3 * d - 2) - 1 := card_chartVar hr hd
  have hNM : N < M := by
    rw [hN]
    exact Nat.sub_lt_sub_right (Nat.mul_pos hr (by omega)) hdim
  obtain ⟨D, hD1, hgap⟩ := exists_degree_dim_gap hNM
  -- Domain: coefficients on degree-D monomials in d^3 variables.
  -- Codomain: box of exponent vectors (ChartVar r d -> Fin (4 * D + 1)).
  let polyOf : (_root_.Sym (BasisIdx (cube d)) D → ℂ) →ₗ[ℂ] Poly (cube d) := {
    toFun := fun c => ∑ s : _root_.Sym (BasisIdx (cube d)) D,
      monomial (Multiset.toFinsupp s.val) (c s)
    map_add' := fun c₁ c₂ => by
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    map_smul' := fun a c => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_monomial,
        smul_eq_mul]
  }
  let boxCoeff : MvPolynomial (ChartVar r d) ℂ →ₗ[ℂ]
      ((ChartVar r d → Fin (4 * D + 1)) → ℂ) := {
    toFun := fun q g => q.coeff (Finsupp.equivFunOnFinite.symm fun x => (g x).val)
    map_add' := fun q₁ q₂ => by ext g; simp
    map_smul' := fun a q => by ext g; simp
  }
  let pullLM : (_root_.Sym (BasisIdx (cube d)) D → ℂ) →ₗ[ℂ]
      ((ChartVar r d → Fin (4 * D + 1)) → ℂ) :=
    boxCoeff.comp ((aeval (chartEntry r d)).toLinearMap.comp polyOf)
  have hcard_dom : Fintype.card (_root_.Sym (BasisIdx (cube d)) D) = (D + M).choose M := by
    have hcell : Fintype.card (BasisIdx (cube d)) = d ^ 3 := by
      simp [BasisIdx, cube, Fintype.card_pi]
    rw [Sym.card_sym_eq_choose, hcell, show d ^ 3 + D - 1 = D + M by omega]
    have hsym := Nat.choose_symm (show D ≤ D + M by omega)
    rw [show D + M - D = M by omega] at hsym
    exact hsym.symm
  have hcard_cod : Fintype.card (ChartVar r d → Fin (4 * D + 1)) = (4 * D + 1) ^ N := by
    simp [N]
  have hlt_fin : finrank ℂ ((ChartVar r d → Fin (4 * D + 1)) → ℂ) <
      finrank ℂ (_root_.Sym (BasisIdx (cube d)) D → ℂ) := by
    rw [Module.finrank_pi, Module.finrank_pi, hcard_dom, hcard_cod]
    exact hgap
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := pullLM) hlt_fin)
  let P : Poly (cube d) := polyOf c
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hc_ne
    ext s
    have hcoeff := congrArg (fun q => q.coeff (Multiset.toFinsupp s.val)) hP0
    simp only [P, polyOf, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial,
      AddMonoidAlgebra.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single s] at hcoeff
    · simpa using hcoeff
    · intro s' _ hne
      have hne' : Multiset.toFinsupp s'.val ≠ Multiset.toFinsupp s.val := by
        intro heq
        exact hne (Subtype.ext (Multiset.toFinsupp.injective heq))
      simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ s)).elim
  have hP_hom : P.IsHomogeneous D := by
    apply IsHomogeneous.sum
    intro s _
    apply isHomogeneous_monomial
    have h1 : (Multiset.toFinsupp s.val).sum (fun _ k => k) = s.val.card := by
      simp [Finsupp.sum]
    rw [Finsupp.degree_apply]
    exact h1.trans s.property
  -- Show aeval (chartEntry r d) P = 0 (all exponents are <= 4 * D, where boxCoeff vanishes).
  have hpull_deg : (aeval (chartEntry r d) P).totalDegree ≤ 4 * D := by
    simp only [P, polyOf, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    apply totalDegree_finsetSum_le
    intro s _
    have hmon : monomial (Multiset.toFinsupp s.val) (c s) =
        c s • monomial (Multiset.toFinsupp s.val) (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul]
    exact (totalDegree_smul_le _ _).trans (totalDegree_aeval_chartEntry s)
  have hpull_zero : aeval (chartEntry r d) P = 0 := by
    ext f
    change (aeval (chartEntry r d) P).coeff f = 0
    by_cases hbox : ∀ x : ChartVar r d, f x ≤ 4 * D
    · let g : ChartVar r d → Fin (4 * D + 1) := fun x => ⟨f x, Nat.lt_succ_of_le (hbox x)⟩
      have hf_eq : (Finsupp.equivFunOnFinite.symm fun x => (g x).val) = f := by
        ext x; rfl
      have h0 := congrFun hc_ker g
      simpa [pullLM, boxCoeff, P, hf_eq] using h0
    · push Not at hbox
      obtain ⟨x, hx⟩ := hbox
      by_contra hne
      have hf_mem : f ∈ (aeval (chartEntry r d) P).support := mem_support_iff.mpr hne
      have hle := Finset.le_sup (f := fun s : ChartVar r d →₀ ℕ => s.sum fun _ e => e) hf_mem
      have hx_le : f x ≤ f.sum (fun _ e => e) := by
        by_cases hfx : f x = 0
        · omega
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hfx)
      have htot : f.sum (fun _ e => e) ≤ 4 * D := hle.trans hpull_deg
      omega
  -- Now deduce Vanishes r (eval · P) using rescaling on the open dense chart + Zariski density.
  have hvan : Vanishes r (fun x => eval x P) := by
    -- Express P(secantMap z v) as an MvPolynomial in the (r + 3*r*d) parameters!
    let Param := Fin r ⊕ (Fin r × Fin 3 × Fin d)
    let secPoly (a : BasisIdx (cube d)) : MvPolynomial Param ℂ :=
      ∑ t : Fin r, X (Sum.inl t) * ∏ i : Fin 3, X (Sum.inr (t, i, a i))
    let Q : MvPolynomial Param ℂ := aeval secPoly P
    have hQ_eval (z : Fin r → ℂ) (v : Fin r → Factors (cube d)) :
        eval (Sum.elim z (fun p => v p.1 p.2.1 p.2.2)) Q = eval (secantMap (cube d) r z v) P := by
      unfold Q
      let u : Param → ℂ := Sum.elim z fun p => v p.1 p.2.1 p.2.2
      have hh := comp_aeval_apply secPoly (aeval u) P
      simp only [aeval_eq_eval] at hh
      rw [hh]
      apply congrArg (fun w : BasisIdx (cube d) → ℂ => eval w P)
      funext a
      unfold u
      simp [secPoly, secantMap, rankOne]
    -- Denominator polynomial: z_0 * prod_{t, i} v_{t, i, 0}.
    let t0 : Fin r := ⟨0, hr⟩
    let j0 : Fin d := ⟨0, hd⟩
    let denom : MvPolynomial Param ℂ :=
      X (Sum.inl t0) * ∏ p : Fin r × Fin 3, X (Sum.inr (p.1, p.2, j0))
    have hdenom_ne : denom ≠ 0 := by
      refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun p _ => X_ne_zero _)
    have hprod_zero : denom * Q = 0 := by
      apply MvPolynomial.funext
      intro u
      rw [map_mul, map_zero]
      by_cases hdz : eval u denom = 0
      · rw [hdz, zero_mul]
      · -- u gives nonzero z_0 and nonzero v_{t, i, 0} for all t, i.
        let z : Fin r → ℂ := fun t => u (Sum.inl t)
        let v : Fin r → Factors (cube d) := fun t i j => u (Sum.inr (t, i, j))
        have hu_eq : u = Sum.elim z (fun p => v p.1 p.2.1 p.2.2) := by
          ext (t | ⟨t, i, j⟩) <;> rfl
        have hz0 : z t0 ≠ 0 := by
          intro h; apply hdz; simp [denom, z, h]
        have hv0 : ∀ t i, v t i j0 ≠ 0 := by
          intro t i h; apply hdz
          simp only [denom, map_mul, eval_X, map_prod]
          exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (t, i)) h)
        let lam : ℂ := z t0 * ∏ i : Fin 3, v t0 i j0
        have hlam_ne : lam ≠ 0 := mul_ne_zero hz0
          (Finset.prod_ne_zero_iff.mpr fun i _ => hv0 t0 i)
        -- Define chart evaluation coordinates w : ChartVar r d -> C.
        let w : ChartVar r d → ℂ := fun x =>
          match x with
          | Sum.inl k =>
              let t : Fin r := ⟨k.val + 1, by omega⟩
              (z t * ∏ i : Fin 3, v t i j0) / lam
          | Sum.inr (t, i, k) => v t i ⟨k.val + 1, show k.val + 1 < d by omega⟩ / v t i j0
        have hsec_eq : secantMap (cube d) r z v =
            lam • (fun a => eval w (chartEntry r d a)) := by
          ext a
          simp only [secantMap, rankOne, Pi.smul_apply, smul_eq_mul, chartEntry, map_sum,
            map_mul, map_prod, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hv_fac (i : Fin 3) :
              v t i (a i) = v t i j0 * eval w (vChart (r := r) t i (a i)) := by
            unfold vChart
            by_cases ha0 : (a i).val = 0
            · simp only [ha0, ↓reduceDIte, map_one, mul_one]
              congr 1; exact Fin.ext ha0
            · simp only [ha0, ↓reduceDIte, eval_X, w]
              have he : (a i).val - 1 + 1 = (a i).val := Nat.sub_add_cancel (by omega)
              have hfin : (⟨(a i).val - 1 + 1, by rw [he]; exact (a i).isLt⟩ : Fin d) = a i := Fin.ext he
              rw [hfin, mul_div_cancel₀ _ (hv0 t i)]
          have hprod_v : ∏ i : Fin 3, v t i (a i) =
              (∏ i : Fin 3, v t i j0) * ∏ i : Fin 3, eval w (vChart (r := r) t i (a i)) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ => hv_fac i
          rw [hprod_v]
          have hz_fac : lam * eval w (zChart (d := d) t) = z t * ∏ i : Fin 3, v t i j0 := by
            unfold zChart
            by_cases ht0 : t.val = 0
            · simp only [ht0, ↓reduceDIte, map_one, mul_one, lam]
              have hfin : t0 = t := Fin.ext ht0.symm
              rw [hfin]
            · simp only [ht0, ↓reduceDIte, eval_X, w]
              have hfin : (⟨t.val - 1 + 1, by omega⟩ : Fin r) = t :=
                Fin.ext (Nat.sub_add_cancel (by omega))
              rw [hfin, mul_div_cancel₀ _ hlam_ne]
          calc z t * ((∏ i : Fin 3, v t i j0) * ∏ i : Fin 3, eval w (vChart (r := r) t i (a i)))
              = (z t * ∏ i : Fin 3, v t i j0) * ∏ i : Fin 3, eval w (vChart (r := r) t i (a i)) := by ring
            _ = (lam * eval w (zChart (d := d) t)) * ∏ i : Fin 3, eval w (vChart (r := r) t i (a i)) := by
                rw [hz_fac]
            _ = lam * (eval w (zChart (d := d) t) * ∏ i : Fin 3, eval w (vChart (r := r) t i (a i))) := by
                ring
        have heval_chart : eval (fun a => eval w (chartEntry r d a)) P = 0 := by
          have h := congrArg (eval w) hpull_zero
          rw [map_zero] at h
          have hh := comp_aeval_apply (chartEntry r d) (aeval w) P
          simp only [aeval_eq_eval] at hh
          exact hh.symm.trans h
        have hQ0 : eval u Q = 0 := by
          rw [hu_eq, hQ_eval, hsec_eq]
          have hhom := hP_hom.eval_smul lam (fun a => eval w (chartEntry r d a))
          rw [hhom, heval_chart, mul_zero]
        rw [hQ0, mul_zero]
    have hQ_zero : Q = 0 := (mul_eq_zero.mp hprod_zero).resolve_left hdenom_ne
    intro z v
    change eval (secantMap (cube d) r z v) P = 0
    rw [← hQ_eval z v, hQ_zero, map_zero]
  exact ⟨D, hD1, P, hP_ne, hP_hom, (closure_iff P).mpr hvan⟩

/-- Non-filling corollary: whenever `r * (3 * d - 2) < d^3`, `secant (cube d) r` does not
contain all tensors. -/
theorem exists_not_mem_secant_of_dim_lt {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hdim : r * (3 * d - 2) < d ^ 3) :
    ∃ T : Tensor (cube d), T ∉ secant (cube d) r := by
  obtain ⟨D, _, P, hPne, _, hPvan⟩ := secant_equation_of_dim_lt hd hr hdim
  obtain ⟨T, hT⟩ : ∃ T : Tensor (cube d), eval T P ≠ 0 := by
    by_contra! h
    exact hPne (MvPolynomial.funext fun x => by rw [map_zero]; exact h x)
  exact ⟨T, fun hmem => hT (hPvan T hmem)⟩

end ElementaryDimensionBound

section FullBorderApolarityAndSeparation

/-- Full border apolarity membership (`exists I in Slip_r, I <= Ann(T)`), equivalent by
Buczynska-Buczynski Theorem 3.15 to `T in sigma_r`. -/
def FullBorderApolar (d r : ℕ) (T : Tensor (cube d)) : Prop :=
  T ∈ secant (cube d) r

/-- Every tensor in `C^d x C^d x C^d` is a sum of at most `d^3` pure basis tensors. -/
theorem fullBorderApolar_cube_pow (d : ℕ) (T : Tensor (cube d)) :
    FullBorderApolar d (d ^ 3) T := by
  have hcard : Fintype.card (BasisIdx (cube d)) = d ^ 3 := by
    simp [BasisIdx, cube, Fintype.card_pi]
  let e : Fin (d ^ 3) ≃ BasisIdx (cube d) := Fintype.equivOfCardEq (by simp [hcard])
  let z : Fin (d ^ 3) → ℂ := fun t => T (e t)
  let v : Fin (d ^ 3) → Factors (cube d) := fun t i j => if j = e t i then 1 else 0
  have hT : T = secantMap (cube d) (d ^ 3) z v := by
    ext a
    unfold secantMap rankOne
    rw [Finset.sum_eq_single (e.symm a)]
    · simp [z, v]
    · intro t _ hne
      have hne' : e t ≠ a := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, e t i ≠ a i := by
        by_contra! h; exact hne' (funext h)
      have hp0 : ∏ j : Fin 3, v t j (a j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [v, hi.symm])
      rw [hp0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  intro q hq
  exact hq T ⟨z, v, hT⟩

/-- Generic border rank (filling rank) `r_fill(d)`: least `r` such that every tensor in
`C^d ⊗ C^d ⊗ C^d` is full border apolar of rank `r`. -/
def fillingRank (d : ℕ) : ℕ :=
  sInf {r : ℕ | ∀ T : Tensor (cube d), FullBorderApolar d r T}

theorem fillingRank_spec (d : ℕ) :
    ∀ T : Tensor (cube d), FullBorderApolar d (fillingRank d) T :=
  Nat.sInf_mem (s := {r : ℕ | ∀ T : Tensor (cube d), FullBorderApolar d r T})
    ⟨d ^ 3, fullBorderApolar_cube_pow d⟩

theorem fillingRank_le_cube (d : ℕ) : fillingRank d ≤ d ^ 3 :=
  Nat.sInf_le (fullBorderApolar_cube_pow d)

/-- Elementary dimension lower bound: `d^3 <= fillingRank d * (3 * d - 2)` for `d >= 2`. -/
theorem fillingRank_dim_lower {d : ℕ} (hd : 2 ≤ d) :
    d ^ 3 ≤ fillingRank d * (3 * d - 2) := by
  by_contra! hlt
  have hpos : 1 ≤ fillingRank d := by
    by_contra h0
    have hr0 : fillingRank d = 0 := by omega
    have hT0 : ∀ T : Tensor (cube d), FullBorderApolar d 0 T := hr0 ▸ fillingRank_spec d
    let a0 : BasisIdx (cube d) := fun _ => ⟨0, show 0 < d by omega⟩
    let T1 : Tensor (cube d) := fun _ => 1
    have hvan : eval T1 (X a0 : Poly (cube d)) = 0 :=
      hT0 T1 (X a0) (by rintro _ ⟨z, v, rfl⟩; simp [secantMap])
    simp [T1] at hvan
  obtain ⟨T, hT⟩ := exists_not_mem_secant_of_dim_lt (by omega) hpos hlt
  exact hT (fillingRank_spec d T)

/-- Exception at `d = 3`: the `9 x 9` Strassen exterior flattening certifies that
`sigma_4` does not fill `C^3 ⊗ C^3 ⊗ C^3`, so `5 <= fillingRank 3`. -/
theorem fillingRank_three_ge_five : 5 ≤ fillingRank 3 := by
  -- Show there exists T : Tensor (cube 3) outside secant (cube 3) 4.
  have hnot4 : ∃ T : Tensor (cube 3), ¬ FullBorderApolar 3 4 T := by
    have h3 : three 3 = cube 3 := by
      ext i; fin_cases i <;> rfl
    let σ : Equiv.Perm (Fin 3) := Equiv.addRight (1 : Fin 3)
    have hσ : ∀ i : Fin 3, σ i ≠ i := by decide
    have hunit : IsUnit (strassen (cyclicTensor σ)) := strassen_invertible σ hσ
    have hdet_ne : (strassen (cyclicTensor σ)).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    -- Every rank-4 tensor has strassen rank <= 4 * 2 = 8 < 9, so G 3 vanishes on sums (three 3) 4.
    have hG_van : Vanishes 4 (fun x => eval x (G 3)) := by
      intro z v
      change eval (secantMap (three 3) 4 z v) (G 3) = 0
      rw [eval_G]
      have hlin : strassen (secantMap (three 3) 4 z v) =
          ∑ t : Fin 4, z t • strassen (rankOne (v t)) := by
        ext ⟨i, u⟩ ⟨j, w⟩
        simp only [strassen, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          secantMap]
        fin_cases i <;> fin_cases j <;>
          simp [skew3, Matrix.cons_val, Finset.sum_neg_distrib, mul_neg]
      have hrk : (strassen (secantMap (three 3) 4 z v)).rank ≤ 8 := by
        rw [hlin]
        have h := rank_sum_bound Finset.univ (fun t : Fin 4 => z t • strassen (rankOne (v t)))
          (k := 2) (fun t => by
            have hh := Matrix.rank_mul_le_right (z t • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ))
              (strassen (rankOne (v t)))
            rw [Matrix.smul_mul, one_mul] at hh
            exact hh.trans (strassen_pure (v t)))
        simpa using h
      by_contra hne
      have hr9 := Matrix.rank_of_det_ne_zero hne
      rw [Fintype.card_prod, Fintype.card_fin] at hr9
      omega
    -- Transport across `h3 : three 3 = cube 3`.
    unfold FullBorderApolar
    rw [← h3]
    refine ⟨cyclicTensor σ, ?_⟩
    intro hmem'
    have h0 := (closure_iff (G 3)).mpr hG_van (cyclicTensor σ) hmem'
    rw [eval_G] at h0
    exact hdet_ne h0
  by_contra! hlt
  have hle4 : fillingRank 3 ≤ 4 := by omega
  obtain ⟨T, hT⟩ := hnot4
  apply hT
  -- Monotonicity of secant in r: r <= 4 implies secant r <= secant 4.
  have hsub : secant (cube 3) (fillingRank 3) ⊆ secant (cube 3) 4 := by
    intro x hx q hq
    apply hx q
    rintro y ⟨z, v, rfl⟩
    let z' : Fin 4 → ℂ := fun t => if h : t.val < fillingRank 3 then z ⟨t.val, h⟩ else 0
    let v' : Fin 4 → Factors (cube 3) := fun t =>
      if h : t.val < fillingRank 3 then v ⟨t.val, h⟩ else fun _ _ => 0
    have hy : secantMap (cube 3) (fillingRank 3) z v = secantMap (cube 3) 4 z' v' := by
      ext a
      unfold secantMap
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun t : Fin 4 => t.val < fillingRank 3)
        (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun t₁ _ t₂ _ h => Fin.ext (congrArg (fun x : Fin (fillingRank 3) => x.val) h))
          (fun s _ => ⟨⟨s.val, lt_of_lt_of_le s.isLt hle4⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, rfl⟩)
          (fun t ht => by
            have hlt' := (Finset.mem_filter.mp ht).2
            simp [z', v', hlt'])
      · intro t _ hnot
        have hge : ¬ t.val < fillingRank 3 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [z', hge]
    rw [hy]
    exact hq _ ⟨z', v', rfl⟩
  exact hsub (fillingRank_spec 3 T)

/-- There is no linear universal upper threshold for full border apolarity:
for every constant `C`, all sufficiently large `d` admit tensors failing
`FullBorderApolar d r T` for every `r <= C * d`. -/
theorem no_linear_threshold_full_border_apolarity (C : ℝ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℕ, (r : ℝ) ≤ C * d →
      ∃ T : Tensor (cube d), ¬ FullBorderApolar d r T := by
  let d₀ := max 2 (⌈3 * max C 0⌉₊ + 1)
  refine ⟨d₀, fun d hd r hr => ?_⟩
  have hd2 : 2 ≤ d := (le_max_left _ _).trans hd
  have hdim : r * (3 * d - 2) < d ^ 3 := by
    have hC : (r : ℝ) ≤ max C 0 * d := hr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg d))
    have hd_gt : 3 * max C 0 < (d : ℝ) := by
      have h1 : ⌈3 * max C 0⌉₊ < d := by omega
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
    have hreal : (r : ℝ) * (3 * (d : ℝ) - 2) < (d : ℝ) ^ 3 := by
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have h1 : (r : ℝ) * (3 * (d : ℝ) - 2) ≤ (max C 0 * d) * (3 * (d : ℝ)) := by
        have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
        exact mul_le_mul hC (by linarith) (by linarith) (by positivity)
      have h2 : (max C 0 * d) * (3 * (d : ℝ)) = (3 * max C 0) * (d : ℝ) ^ 2 := by ring
      have h3 : (3 * max C 0) * (d : ℝ) ^ 2 < (d : ℝ) * (d : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right hd_gt (sq_pos_of_pos hd_pos)
      linarith [show (d : ℝ) * (d : ℝ) ^ 2 = (d : ℝ) ^ 3 by ring]
    have hcast : ((r * (3 * d - 2) : ℕ) : ℝ) = (r : ℝ) * (3 * (d : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num
    have hcast2 : ((d ^ 3 : ℕ) : ℝ) = (d : ℝ) ^ 3 := by push_cast; rfl
    exact_mod_cast (hcast.symm ▸ hcast2.symm ▸ hreal)
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · let a0 : BasisIdx (cube d) := fun _ => ⟨0, show 0 < d by omega⟩
    refine ⟨fun _ => 1, fun hmem => ?_⟩
    have h0 := hmem (X a0) (by rintro _ ⟨z, v, rfl⟩; simp [secantMap])
    simp at h0
  · exact exists_not_mem_secant_of_dim_lt (by omega) hr1 hdim

/-- Restricted necessary-condition test checking all secant equations up to degree `D`. -/
def LowDegreeApolarTest (d r D : ℕ) (T : Tensor (cube d)) : Prop :=
  ∀ p ≤ D, ∀ P : Poly (cube d), Equation (cube d) r p P → eval T P = 0

/-- `LowDegreeApolarTest` is indeed a necessary condition for `FullBorderApolar`. -/
theorem lowDegreeApolarTest_of_fullBorderApolar {d r D : ℕ} {T : Tensor (cube d)}
    (h : FullBorderApolar d r T) : LowDegreeApolarTest d r D T :=
  fun _ _ _ hP => hP.2 T h

/-- Strict separation at linear rank `r = 2 * d`: assuming Theorem 1 (`EndpointEnvelope`),
for any fixed linear degree cutoff `K > 0`, eventually EVERY tensor passes the restricted
low-degree test at rank `2 * d` up to degree `K * d`, while tensors outside `sigma_{2 d}`
exist (failing full border apolarity). -/
theorem separation_full_vs_low_degree (hEnv : EndpointEnvelope) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ d : ℕ in atTop,
      (∀ T : Tensor (cube d), LowDegreeApolarTest d (2 * d) ⌊K * d⌋₊ T) ∧
      (∃ T : Tensor (cube d), ¬ FullBorderApolar d (2 * d) T) := by
  have hdiv := endpoint_divergence hEnv (fun d => 2 * d) (fun δ hδ => by
    filter_upwards with d
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    push_cast; nlinarith) K hK
  obtain ⟨d₀, hd₀⟩ := no_linear_threshold_full_border_apolarity 2
  filter_upwards [hdiv, eventually_ge_atTop d₀] with d ⟨hno, _⟩ hd
  refine ⟨fun T p hp P hP => ?_, hd₀ d hd (2 * d) (by push_cast; linarith)⟩
  have hpK : (p : ℝ) ≤ K * d :=
    (Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity))
  rw [hno p hpK P hP, map_zero]

/-- Explicit witness (Section 8 remark on saturation): in `C[x, y]`, the homogeneous ideal
`I = <x^2, x*y, y^3>` is NOT saturated with respect to the irrelevant ideal `<x, y>`,
since `x ∉ I` whereas `x * x ∈ I` and `y * x ∈ I`. -/
theorem nonsaturated_homogeneous_ideal_witness :
    let x : MvPolynomial (Fin 2) ℂ := X 0
    let y : MvPolynomial (Fin 2) ℂ := X 1
    let I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {x ^ 2, x * y, y ^ 3}
    x ∉ I ∧ x * x ∈ I ∧ y * x ∈ I := by
  intro x y I
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    -- Every element of I has all support monomials of degree >= 2 (vanishes at degree < 2).
    have hlow : ∀ f ∈ I, ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < 2 → f.coeff m = 0 := by
      intro f hf
      refine Submodule.span_induction (motive := fun f _ => ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < 2 → f.coeff m = 0)
        ?_ ?_ ?_ ?_ hf
      · rintro g (rfl | rfl | rfl) m hm
        · have h : x ^ 2 = monomial (Finsupp.single (0 : Fin 2) 2) (1 : ℂ) := by
            simp [x, pow_two, X, ← Finsupp.single_add]
          rw [h, coeff_monomial]
          have hne : Finsupp.single (0 : Fin 2) 2 ≠ m := fun he => by
            have h0 := congrArg (fun k : Fin 2 →₀ ℕ => k 0) he; simp at h0; omega
          simp [Ne.symm hne]
        · have h : x * y = monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : ℂ) := by
            simp [x, y, X]
          rw [h, coeff_monomial]
          have hne : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ m := fun he => by
            have h0 := congrArg (fun k : Fin 2 →₀ ℕ => k 0) he
            have h1 := congrArg (fun k : Fin 2 →₀ ℕ => k 1) he
            simp at h0 h1; omega
          simp [Ne.symm hne]
        · have h : y ^ 3 = monomial (Finsupp.single (1 : Fin 2) 3) (1 : ℂ) := by
            simp [y, pow_succ, X, ← Finsupp.single_add]
          rw [h, coeff_monomial]
          have hne : Finsupp.single (1 : Fin 2) 3 ≠ m := fun he => by
            have h1 := congrArg (fun k : Fin 2 →₀ ℕ => k 1) he; simp at h1; omega
          simp [Ne.symm hne]
      · intro m _; simp
      · intro a b _ _ ha hb m hm; simp [ha m hm, hb m hm]
      · intro a b _ hb m hm
        change (a * b).coeff m = 0
        rw [coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨m₁, m₂⟩ hmem
        rw [Finset.mem_antidiagonal] at hmem
        have h0 : m₁ 0 + m₂ 0 = m 0 := congrArg (fun k : Fin 2 →₀ ℕ => k 0) hmem
        have h1 : m₁ 1 + m₂ 1 = m 1 := congrArg (fun k : Fin 2 →₀ ℕ => k 1) hmem
        rw [hb m₂ (by omega), mul_zero]
    have hx1 : x.coeff (Finsupp.single (0 : Fin 2) 1) = 1 := coeff_X_same _
    exact one_ne_zero (hx1.symm.trans (hlow x hx (Finsupp.single 0 1) (by simp)))
  · rw [← pow_two]
    exact Ideal.subset_span (by simp)
  · rw [mul_comm]
    exact Ideal.subset_span (by simp)

end FullBorderApolarityAndSeparation

end SecantEndpoint
