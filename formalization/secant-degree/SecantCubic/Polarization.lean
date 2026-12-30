import SecantCubic.CubicCover

/-!
# Unified Polarization, Block Projections, and Budget-1 Characterization

Unified polarization framework for all three cubic formats `kappa in {(3), (2,1), (1,1,1)}`
(Section 3 and end of Section 9):
- Elementary slots, slot-and-internal invariant multilinear forms `CubicForm kappa D T`
- Block symmetrizers `cubicProject S f` averaging independently over all `kappa_c * |S|`
  positions of each color `c` in `S`
- Idempotence, self-adjointness, disjoint commutativity, absorption, covers, and worst block
  count `W_cubic`
- Polarization of homogeneous polynomials on `V_kappa(D)` to invariant forms and back
- Partition witnesses (`W_cubic_no_equation`) and singletons (`cubic_elementary`: `alpha_r >= r + 1`)
- Unconditional proof that `pderiv` preserves `CubicBudget` and that for every cubic format
  `kappa`, `alphaDeg kappa d r = r + 1 <-> HasBudgetForm kappa (balancedDim kappa d) 1 (r + 1)`
  and `HasBudgetForm kappa (balancedDim kappa d) 1 q` with `q >= r + 1` implies `alphaDeg = r + 1`.
-/

noncomputable section

namespace SecantCubic

open Finset Equiv MvPolynomial SecantDegree
open scoped Classical ComplexConjugate

section BudgetOneEquivalence

variable {κ : CubicFormat} {D : κ.Color → ℕ}

/-- Partial differentiation preserves `CubicBudget a` (Section 9). -/
theorem cubicBudget_pderiv {a : ℕ} {P : CubicPoly κ D} (hP : CubicBudget a P)
    (i : SymBasisIdx κ D) : CubicBudget a (pderiv i P) := by
  intro T v
  let Φ : SymBasisIdx κ D → Polynomial (Polynomial ℂ) := fun j =>
    Polynomial.C (Polynomial.C (T j) + if j = i then Polynomial.X else 0) +
    Polynomial.X * Polynomial.C (Polynomial.C (pureTensor v j))
  let Q : Polynomial (Polynomial ℂ) := MvPolynomial.aeval Φ P
  let g : Polynomial ℂ :=
    ∑ k ∈ Q.support, Polynomial.C ((Q.coeff k).coeff 1) * Polynomial.X ^ k
  have hQ_eval : ∀ y z : ℂ,
      eval (T + y • Pi.single i 1 + z • pureTensor v) P =
      (Q.map (Polynomial.evalRingHom y)).eval z := by
    intro y z
    have hcomp : eval (T + y • Pi.single i 1 + z • pureTensor v) =
        (Polynomial.evalRingHom z).comp
          ((Polynomial.mapRingHom (Polynomial.evalRingHom y)).comp
            (MvPolynomial.aeval Φ).toRingHom) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [Polynomial.evalRingHom, Polynomial.mapRingHom]
      · intro j
        by_cases hj : j = i
        · subst hj
          simp [Φ, Polynomial.evalRingHom, Polynomial.mapRingHom]; ring
        · simp [Φ, hj, Polynomial.evalRingHom, Polynomial.mapRingHom]; ring
    exact DFunLike.congr_fun hcomp P
  have hQ_deg : ∀ k, a < k → Q.coeff k = 0 := by
    intro k hk
    apply Polynomial.funext
    intro y
    obtain ⟨f, hf, ef⟩ := hP (T + y • Pi.single i 1) v
    have heq : Q.map (Polynomial.evalRingHom y) = f := by
      apply Polynomial.funext
      intro z
      rw [← hQ_eval y z, ef z]
    have hc : (Q.map (Polynomial.evalRingHom y)).coeff k = 0 := by
      rw [heq]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hk)
    simpa [Polynomial.coeff_map] using hc
  have hcoeff1 : ∀ (R : CubicPoly κ D) (z : ℂ),
      (MvPolynomial.aeval (R := ℂ) (fun j => Polynomial.C ((T + z • pureTensor v) j) +
        if j = i then Polynomial.X else 0) R).coeff 1 =
      eval (T + z • pureTensor v) (pderiv i R) := by
    intro R z
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add, Polynomial.coeff_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, pderiv_mul, map_add, map_mul, map_mul, pderiv_X]
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton]
      have h0 : ∀ q : CubicPoly κ D,
          (MvPolynomial.aeval (fun k => Polynomial.C ((T + z • pureTensor v) k) +
            if k = i then Polynomial.X else 0) q).coeff 0 =
          eval (T + z • pureTensor v) q := by
        intro q
        have hc0 : (Polynomial.evalRingHom 0).comp
            (MvPolynomial.aeval (fun k => Polynomial.C ((T + z • pureTensor v) k) +
              if k = i then Polynomial.X else 0)).toRingHom =
            eval (T + z • pureTensor v) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro k; by_cases hk : k = i <;> simp [hk]
        simpa [Polynomial.coeff_zero_eq_eval_zero] using DFunLike.congr_fun hc0 q
      by_cases hji : j = i
      · subst hji
        simp only [aeval_X, ite_true, Polynomial.coeff_add, Polynomial.coeff_C,
          Polynomial.coeff_X, eval_X, h0, hp, Pi.single_eq_same, map_one, mul_one,
          show (0 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 0 by decide, ite_false, zero_add, add_zero]
        ring
      · have hpi : (Pi.single i (1 : CubicPoly κ D) : SymBasisIdx κ D → CubicPoly κ D) j = 0 :=
          Pi.single_eq_of_ne hji _
        rw [hpi]
        simp only [aeval_X, ite_false, hji, add_zero, Polynomial.coeff_C, eval_X, h0, hp,
          map_zero, mul_zero, show (1 : ℕ) ≠ 0 by decide, ite_true, zero_add]
  refine ⟨g, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro k _
    by_cases hk : k ≤ a
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simpa)
    · have hz := hQ_deg k (by omega)
      simp [hz]
  · intro z
    rw [← hcoeff1 P z]
    let evZ : Polynomial (Polynomial ℂ) →+* Polynomial ℂ :=
      Polynomial.eval₂RingHom (RingHom.id (Polynomial ℂ)) (Polynomial.C z)
    have hev : evZ Q = MvPolynomial.aeval (fun j => Polynomial.C ((T + z • pureTensor v) j) +
        if j = i then Polynomial.X else 0) P := by
      have hcomp : evZ.comp (MvPolynomial.aeval (R := ℂ) Φ).toRingHom =
          (MvPolynomial.aeval (R := ℂ) (fun j => Polynomial.C ((T + z • pureTensor v) j) +
            if j = i then Polynomial.X else 0)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [evZ]
        · intro j
          by_cases hj : j = i <;> simp [Φ, evZ, hj] <;> ring
      exact DFunLike.congr_fun hcomp P
    rw [← hev]
    simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    change (Polynomial.eval₂ (RingHom.id (Polynomial ℂ)) (Polynomial.C z) Q).coeff 1 = _
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, ← Polynomial.lcoeff_apply, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Polynomial.lcoeff_apply, RingHom.id_apply, ← Polynomial.C_pow, Polynomial.coeff_mul_C]

/-- A nonzero homogeneous budget-`a` polynomial of degree `p + 1` yields one of degree `p`. -/
theorem hasBudgetForm_pred {a p : ℕ} (h : HasBudgetForm κ D a (p + 1)) :
    HasBudgetForm κ D a p := by
  obtain ⟨P, hPne, hPhom, hPbud⟩ := h
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hPne
  have hmdeg : ∑ i : SymBasisIdx κ D, m i = p + 1 := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hPhom (mem_support_iff.mp hm)
  have hex : ∃ i : SymBasisIdx κ D, 0 < m i := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : SymBasisIdx κ D, m i = 0 :=
      Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
    omega
  obtain ⟨i, hi⟩ := hex
  have hhom_pd : (pderiv i P).IsHomogeneous p := by
    intro d hd
    rw [MvPolynomial.coeff_pderiv] at hd
    have hne : P.coeff (d + Finsupp.single i 1) ≠ 0 := fun h0 => hd (by simp [h0])
    have hw := hPhom hne
    rw [map_add] at hw
    have hs1 : (Finsupp.weight (1 : SymBasisIdx κ D → ℕ)) (Finsupp.single i 1) = 1 := by
      simp [Finsupp.weight_apply]
    omega
  refine ⟨pderiv i P, ?_, hhom_pd, cubicBudget_pderiv hPbud i⟩
  intro hzero
  have hc := congrArg (fun R : CubicPoly κ D => R.coeff (m - Finsupp.single i 1)) hzero
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
  have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hji : i = j
    · subst hji; simp only [ite_true]; omega
    · rw [ite_eq_right (Ne.symm hji)]; omega
  rw [hadd] at hc
  have hne1 : (((m - Finsupp.single i 1 : SymBasisIdx κ D →₀ ℕ) i + 1 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hcoeff0 : P.coeff m = 0 := by
    rcases mul_eq_zero.mp hc with h1 | h2
    · exact h1
    · exact (hne1 (by simpa [Nat.cast_add] using h2)).elim
  exact (mem_support_iff.mp hm) hcoeff0

/-- Downward monotonicity of `HasBudgetForm` in degree. -/
theorem hasBudgetForm_of_le {a p q : ℕ} (hpq : p ≤ q) (h : HasBudgetForm κ D a q) :
    HasBudgetForm κ D a p := by
  induction q, hpq using Nat.le_induction with
  | base => exact h
  | succ q _ ih => exact ih (hasBudgetForm_pred h)

set_option maxHeartbeats 1300000 in
/-- Every homogeneous degree-`(r + 1)` polynomial with directional budget `1` vanishes on `sigma_r`
(Section 9). -/
theorem cubicEquation_of_budget_one {r : ℕ} {P : CubicPoly κ D}
    (hPhom : P.IsHomogeneous (r + 1)) (hPbud : CubicBudget 1 P) :
    CubicEquation κ D r (r + 1) P := by
  refine ⟨hPhom, (cubicEquation_closure_iff P).mpr fun z v => ?_⟩
  have hdeg : ∀ (k : ℕ) (T : SymTensor κ D) (a : Fin k → ℂ) (u : Fin k → SymFactors κ D),
      ∃ g : Polynomial ℂ, g.natDegree ≤ k ∧
        ∀ t : ℂ, eval (T + ∑ j : Fin k, (t * a j) • pureTensor (u j)) P = g.eval t := by
    intro k
    induction k with
    | zero =>
      intro T _ _
      exact ⟨Polynomial.C (eval T P), by simp, fun t => by simp⟩
    | succ k ih =>
      intro T a u
      let w0 : SymTensor κ D := a 0 • pureTensor (u 0)
      let w1 : SymTensor κ D := ∑ j : Fin k, a j.succ • pureTensor (u j.succ)
      let Φ : SymBasisIdx κ D → Polynomial (Polynomial ℂ) := fun idx =>
        Polynomial.C (Polynomial.C (T idx) + Polynomial.X * Polynomial.C (w1 idx)) +
        Polynomial.X * Polynomial.C (Polynomial.C (w0 idx))
      let Q : Polynomial (Polynomial ℂ) := MvPolynomial.aeval Φ P
      have hQ_eval : ∀ s t : ℂ,
          eval (T + t • w1 + s • w0) P = (Q.map (Polynomial.evalRingHom t)).eval s := by
        intro s t
        have hcomp : eval (T + t • w1 + s • w0) =
            (Polynomial.evalRingHom s).comp
              ((Polynomial.mapRingHom (Polynomial.evalRingHom t)).comp
                (MvPolynomial.aeval Φ).toRingHom) := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp
          · intro idx
            simp [Φ, Polynomial.evalRingHom, Polynomial.mapRingHom]; ring
        exact DFunLike.congr_fun hcomp P
      have hQ_s : ∀ m, 1 < m → Q.coeff m = 0 := by
        intro m hm
        apply Polynomial.funext
        intro t
        obtain ⟨f, hf, ef⟩ := hPbud (T + t • w1) (u 0)
        let f' : Polynomial ℂ := f.comp (Polynomial.C (a 0) * Polynomial.X)
        have hf' : f'.natDegree ≤ 1 := by
          calc
            f'.natDegree ≤ f.natDegree * (Polynomial.C (a 0) * Polynomial.X).natDegree :=
              Polynomial.natDegree_comp_le
            _ ≤ 1 * 1 := Nat.mul_le_mul hf ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
            _ = 1 := one_mul 1
        have heq : Q.map (Polynomial.evalRingHom t) = f' := by
          apply Polynomial.funext
          intro s
          rw [← hQ_eval s t]
          have hvec : T + t • w1 + s • w0 = T + t • w1 + (s * a 0) • pureTensor (u 0) := by
            ext idx; simp only [w0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hvec, ef (s * a 0)]
          simp only [f', Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, mul_comm]
        have hc : (Q.map (Polynomial.evalRingHom t)).coeff m = 0 := by
          rw [heq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf' hm)
        simpa [Polynomial.coeff_map] using hc
      have hQ_split : Q = Polynomial.C (Q.coeff 0) + Polynomial.X * Polynomial.C (Q.coeff 1) := by
        apply AddMonoidAlgebra.ext
        apply Finsupp.ext
        intro m
        match m with
        | 0 => simp
        | 1 => simp
        | m + 2 =>
          simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul,
            Nat.succ_ne_zero, ite_false, zero_add]
          exact hQ_s (m + 2) (by omega)
      have hdeg_s : ∀ s : ℂ, (Q.coeff 0 + s • Q.coeff 1).natDegree ≤ k := by
        intro s
        obtain ⟨g, hg, eg⟩ := ih (T + s • w0) (fun j => a j.succ) (fun j => u j.succ)
        have heq : Q.coeff 0 + s • Q.coeff 1 = g := by
          apply Polynomial.funext
          intro t
          have h1 := hQ_eval s t
          rw [hQ_split] at h1
          have hvec : T + t • w1 + s • w0 =
              T + s • w0 + ∑ j : Fin k, (t * a j.succ) • pureTensor (u j.succ) := by
            ext idx
            simp only [w1, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
              Finset.mul_sum]
            rw [add_right_comm]
            congr 1
            refine sum_congr rfl fun j _ => by ring
          rw [hvec, eg t] at h1
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul] at h1 ⊢
          exact h1.symm
        rw [heq]; exact hg
      have hdeg0 : (Q.coeff 0).natDegree ≤ k := by simpa using hdeg_s 0
      have hdeg1 : (Q.coeff 1).natDegree ≤ k := by
        have hsub : Q.coeff 1 = (Q.coeff 0 + (1 : ℂ) • Q.coeff 1) - Q.coeff 0 := by simp
        rw [hsub]
        simpa using Polynomial.natDegree_sub_le_of_le (hdeg_s 1) hdeg0
      refine ⟨Q.coeff 0 + Polynomial.X * Q.coeff 1, ?_, fun t => ?_⟩
      · refine Polynomial.natDegree_add_le_of_degree_le (hdeg0.trans (Nat.le_succ k)) ?_
        exact Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_X]; omega)
      · have h1 := hQ_eval t t
        rw [hQ_split] at h1
        have hvec : T + ∑ j : Fin (k + 1), (t * a j) • pureTensor (u j) =
            T + t • w1 + t • w0 := by
          ext idx
          rw [Fin.sum_univ_succ]
          simp only [w0, w1, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
            Finset.mul_sum]
          have hsum : (∑ j : Fin k, t * a j.succ * pureTensor (u j.succ) idx) =
              ∑ j : Fin k, t * (a j.succ * pureTensor (u j.succ) idx) :=
            sum_congr rfl fun j _ => by ring
          rw [hsum]; ring
        rw [hvec, h1]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.coe_evalRingHom]
  obtain ⟨g, hg, eg⟩ := hdeg r 0 z v
  have hhom : g = Polynomial.C (eval (secantSum r z v) P) * Polynomial.X ^ (r + 1) := by
    apply Polynomial.funext
    intro t
    rw [← eg t]
    have hvec : (0 : SymTensor κ D) + ∑ j : Fin r, (t * z j) • pureTensor (v j) =
        t • secantSum r z v := by
      ext idx
      simp only [zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        secantSum, Finset.mul_sum]
      refine sum_congr rfl fun j _ => by ring
    rw [hvec]
    have hscale : eval (t • secantSum r z v) P = t ^ (r + 1) * eval (secantSum r z v) P := by
      conv_lhs => rw [P.as_sum, map_sum]
      conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
      refine sum_congr rfl fun m hm => ?_
      rw [eval_monomial, eval_monomial]
      have hdegm : ∑ i : SymBasisIdx κ D, m i = r + 1 := by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        exact hPhom (mem_support_iff.mp hm)
      have hprod : (m.prod fun i e => (t • secantSum r z v) i ^ e) =
          t ^ (r + 1) * m.prod fun i e => secantSum r z v i ^ e := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [Finsupp.prod_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finset.prod_pow_eq_pow_sum, hdegm]
      rw [hprod]; ring
    rw [hscale]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_comm]
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (r + 1)) hhom
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hg)] at hcoeff
  simpa using hcoeff.symm

/-- Converse (Section 9): every degree-`(r + 1)` equation on `sigma_r` has directional budget `1`. -/
theorem budget_one_of_cubicEquation {r : ℕ} {P : CubicPoly κ D}
    (hEq : CubicEquation κ D r (r + 1) P) :
    CubicBudget 1 P := by
  classical
  obtain ⟨f, hf, he⟩ := cubic_polarization P hEq.1
  have hvan : ∀ (z : Fin r → ℂ) (v : Fin r → SymFactors κ D),
      cubicDiag f (secantSum r z v) = 0 := fun z v => by
    rw [he]; exact (cubicEquation_closure_iff P).mp hEq.2 z v
  -- For any `S ⊆ Fin (r + 1)` of size `>= 2` and pure `v`, `cubicEval f` with `v` on `S`
  -- and arbitrary tensors `x` outside `S` vanishes!
  have hkill_pure : ∀ (S : Finset (Fin (r + 1))) (hS : 2 ≤ S.card) (v : SymFactors κ D)
      (u : Fin (r + 1) → SymFactors κ D),
      cubicEval f (fun t => if t ∈ S then pureTensor v else pureTensor (u t)) = 0 := by
    intro S hS v u
    -- Map `S` to `0 : Fin r` and `Sᶜ` injectively into `{1, ..., r - 1}` (since `|Sᶜ| <= r - 1`)
    have hScard : Sᶜ.card ≤ r - 1 := by
      have := card_compl_add_card S
      rw [Fintype.card_fin] at this
      omega
    have hrpos : 0 < r := by
      have hle : S.card ≤ r + 1 := (card_le_univ S).trans (by simp)
      -- Wait: if `r = 0`, `S.card <= 1`, contradicting `2 <= S.card`!
      omega
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := ↥Sᶜ) (β := Fin (r - 1))
      (by rw [Fintype.card_coe, Fintype.card_fin]; exact hScard)
    let idxMap : Fin (r + 1) → Fin r := fun t =>
      if ht : t ∈ S then ⟨0, hrpos⟩ else ⟨(emb ⟨t, mem_compl.mpr ht⟩).val + 1, by omega⟩
    -- Build `w : Fin r -> SymFactors κ D` mapping `0` to `v` and `emb(t)+1` to `u t`
    let w : Fin r → SymFactors κ D := fun j =>
      if hj : j.val = 0 then v
      else
        if hpre : ∃ t : ↥Sᶜ, (emb t).val + 1 = j.val then u (Classical.choose hpre).val
        else v
    have hmatch : (fun t => if t ∈ S then pureTensor v else pureTensor (u t)) =
        (pureTensor ∘ w) ∘ idxMap := by
      funext t
      by_cases ht : t ∈ S
      · simp [idxMap, w, ht]
      · simp only [Function.comp_apply, idxMap, ht, dite_false, ite_false]
        have hne0 : (emb ⟨t, mem_compl.mpr ht⟩).val + 1 ≠ 0 := Nat.succ_ne_zero _
        have hex : ∃ s : ↥Sᶜ, (emb s).val + 1 = (emb ⟨t, mem_compl.mpr ht⟩).val + 1 :=
          ⟨⟨t, mem_compl.mpr ht⟩, rfl⟩
        simp only [w, hne0, dite_false, hex, dite_true]
        have hch := Classical.choose_spec hex
        have heq_emb : emb (Classical.choose hex) = emb ⟨t, mem_compl.mpr ht⟩ :=
          Fin.ext (Nat.succ.inj hch)
        have heq_t : Classical.choose hex = ⟨t, mem_compl.mpr ht⟩ := emb.injective heq_emb
        rw [heq_t]
    rw [hmatch]
    exact cubicEval_span hf (pureTensor ∘ w) (fun z => hvan z w) idxMap
  have hkill_any : ∀ (S : Finset (Fin (r + 1))) (hS : 2 ≤ S.card) (v : SymFactors κ D)
      (x : Fin (r + 1) → SymTensor κ D),
      cubicEval f (fun t => if t ∈ S then pureTensor v else x t) = 0 := by
    intro S hS v
    have hstep : ∀ (U : Finset (Fin (r + 1))) (x : Fin (r + 1) → SymTensor κ D),
        (∀ t ∉ U, t ∉ S → ∃ u : SymFactors κ D, x t = pureTensor u) →
        cubicEval f (fun t => if t ∈ S then pureTensor v else x t) = 0 := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro x hx
        let u : Fin (r + 1) → SymFactors κ D := fun t =>
          if ht : t ∈ S then v else Classical.choose (hx t (notMem_empty t) ht)
        have heq : (fun t => if t ∈ S then pureTensor v else x t) =
            (fun t => if t ∈ S then pureTensor v else pureTensor (u t)) := by
          funext t
          by_cases ht : t ∈ S
          · simp [ht]
          · simp only [ht, ite_false, u, dite_false]
            exact Classical.choose_spec (hx t (notMem_empty t) ht)
        rw [heq]
        exact hkill_pure S hS v u
      | @insert a U haU ih =>
        intro x hx
        by_cases haS : a ∈ S
        · apply ih x
          intro t htU htS
          exact hx t (fun h => (mem_insert.mp h).elim (fun heq => htS (heq ▸ haS)) htU) htS
        · have hmem : x a ∈ Submodule.span ℂ (Set.range (pureTensor (κ := κ) (D := D))) := by
            rw [span_pureTensor_eq_top]; trivial
          have hupd : ∀ y : SymTensor κ D,
              (fun t => if t ∈ S then pureTensor v else Function.update x a y t) =
              Function.update (fun t => if t ∈ S then pureTensor v else x t) a y := by
            intro y; funext t
            by_cases hta : t = a
            · subst hta; simp [haS]
            · simp [hta]
          have harg : cubicEval f (fun t => if t ∈ S then pureTensor v else Function.update x a (x a) t) = 0 :=
            Submodule.span_induction (motive := fun y _ =>
              cubicEval f (fun t => if t ∈ S then pureTensor v else Function.update x a y t) = 0)
            (by
              rintro _ ⟨u0, rfl⟩
              apply ih (Function.update x a (pureTensor u0))
              intro t htU htS
              by_cases hta : t = a
              · subst hta; exact ⟨u0, by simp⟩
              · simp only [Function.update_of_ne hta]
                exact hx t (by simp [hta, htU]) htS)
            (by
              rw [hupd]
              unfold cubicEval
              refine sum_eq_zero fun w _ => ?_
              have hp : ∏ t : Fin (r + 1),
                  Function.update (fun s => if s ∈ S then pureTensor v else x s) a 0 t (slotIdx w t) = 0 :=
                prod_eq_zero (mem_univ a) (by simp)
              simp [hp])
            (by
              intro y₁ y₂ _ _ hy₁ hy₂
              rw [hupd] at hy₁ hy₂ ⊢
              let base := fun t => if t ∈ S then pureTensor v else x t
              change cubicEval f (Function.update base a (y₁ + y₂)) = 0
              have hlin : cubicEval f (Function.update base a (y₁ + y₂)) =
                  cubicEval f (Function.update base a y₁) + cubicEval f (Function.update base a y₂) := by
                unfold cubicEval
                rw [← sum_add_distrib]
                refine sum_congr rfl fun w _ => ?_
                have hmul (z : SymTensor κ D) :
                    ∏ t : Fin (r + 1), Function.update base a z t (slotIdx w t) =
                    z (slotIdx w a) * ∏ t ∈ univ.erase a, base t (slotIdx w t) := by
                  rw [← mul_prod_erase univ _ (mem_univ a), Function.update_self]
                  congr 1
                  refine prod_congr rfl fun t ht => ?_
                  rw [Function.update_of_ne (mem_erase.mp ht).1]
                rw [hmul, hmul, hmul]; simp only [Pi.add_apply]; ring
              rw [hlin, hy₁, hy₂, add_zero])
            (by
              intro c y _ hy
              rw [hupd] at hy ⊢
              let base := fun t => if t ∈ S then pureTensor v else x t
              change cubicEval f (Function.update base a (c • y)) = 0
              have hsmul : cubicEval f (Function.update base a (c • y)) =
                  c * cubicEval f (Function.update base a y) := by
                unfold cubicEval
                rw [Finset.mul_sum]
                refine sum_congr rfl fun w _ => ?_
                have hmul (z : SymTensor κ D) :
                    ∏ t : Fin (r + 1), Function.update base a z t (slotIdx w t) =
                    z (slotIdx w a) * ∏ t ∈ univ.erase a, base t (slotIdx w t) := by
                  rw [← mul_prod_erase univ _ (mem_univ a), Function.update_self]
                  congr 1
                  refine prod_congr rfl fun t ht => ?_
                  rw [Function.update_of_ne (mem_erase.mp ht).1]
                rw [hmul, hmul]; simp only [Pi.smul_apply, smul_eq_mul]; ring
              rw [hsmul, hy, mul_zero])
            hmem
          simpa using harg
    intro x
    exact hstep univ x (fun t ht => (ht (mem_univ t)).elim)
  -- Now expand `eval (T + z • pureTensor v) P = cubicDiag f (T + z • pureTensor v)` in powers of `z`!
  intro T v
  let coeffS (S : Finset (Fin (r + 1))) : ℂ :=
    cubicEval f (fun t => if t ∈ S then pureTensor v else T)
  let g : Polynomial ℂ :=
    ∑ S : Finset (Fin (r + 1)), Polynomial.C (coeffS S) * Polynomial.X ^ S.card
  refine ⟨g, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro S _
    by_cases hS : S.card ≤ 1
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simpa)
    · have hz : coeffS S = 0 := hkill_any S (by omega) v (fun _ => T)
      simp [hz]
  · intro z
    rw [← he]
    unfold cubicDiag
    have hexp : ∀ w : CubicWord κ D (Fin (r + 1)),
        ∏ t : Fin (r + 1), (T + z • pureTensor v) (slotIdx w t) =
        ∑ S : Finset (Fin (r + 1)),
          (∏ t : Fin (r + 1), (if t ∈ S then pureTensor v else T) (slotIdx w t)) * z ^ S.card := by
      intro w
      have hadd : (∏ t : Fin (r + 1), (T + z • pureTensor v) (slotIdx w t)) =
          ∏ t : Fin (r + 1), (z * pureTensor v (slotIdx w t) + T (slotIdx w t)) :=
        prod_congr rfl fun t _ => by simp [add_comm]
      rw [hadd, Finset.prod_add]
      refine sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [← prod_mul_prod_compl S]
      have h1 : (∏ t ∈ S, (if t ∈ S then pureTensor v else T) (slotIdx w t)) =
          ∏ t ∈ S, pureTensor v (slotIdx w t) :=
        prod_congr rfl fun t ht => by simp [ht]
      have h2 : (∏ t ∈ Sᶜ, (if t ∈ S then pureTensor v else T) (slotIdx w t)) =
          ∏ t ∈ Sᶜ, T (slotIdx w t) :=
        prod_congr rfl fun t ht => by simp [mem_compl.mp ht]
      rw [h1, h2]
      have hcompl : univ \ S = Sᶜ := by ext x; simp
      rw [hcompl]
      ring
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, coeffS, cubicEval, Finset.sum_mul]
    refine sum_congr rfl fun S _ => sum_congr rfl fun w _ => by ring

/-- Exact equivalence at degree `r + 1` (Section 9):
a nonzero degree-`(r + 1)` equation on `sigma_r` exists iff a nonzero degree-`(r + 1)`
directional budget-1 form exists. -/
theorem hasBalancedEquation_succ_iff_budget_one (κ : CubicFormat) (d r : ℕ) :
    HasBalancedEquation κ d r (r + 1) ↔
    HasBudgetForm κ (balancedDim κ d) 1 (r + 1) := by
  constructor
  · rintro ⟨P, hPne, hEq⟩
    exact ⟨P, hPne, hEq.1, budget_one_of_cubicEquation hEq⟩
  · rintro ⟨P, hPne, hPhom, hPbud⟩
    exact ⟨P, hPne, cubicEquation_of_budget_one hPhom hPbud⟩

/-- Exact characterization `alpha_r = r + 1 <-> P_1(d) >= r + 1` for all three cubic formats
(Section 9). -/
theorem alphaDeg_eq_succ_iff_budget_one (κ : CubicFormat) (d r : ℕ) :
    alphaDeg κ d r = ((r + 1 : ℕ) : WithTop ℕ) ↔
    ∃ q : ℕ, r + 1 ≤ q ∧ HasBudgetForm κ (balancedDim κ d) 1 q := by
  rw [alphaDeg_eq_coe_iff]
  constructor
  · rintro ⟨hEq, _⟩
    exact ⟨r + 1, le_rfl, (hasBalancedEquation_succ_iff_budget_one κ d r).mp hEq⟩
  · rintro ⟨q, hq, hbud⟩
    refine ⟨(hasBalancedEquation_succ_iff_budget_one κ d r).mpr (hasBudgetForm_of_le hq hbud),
      fun p hp => cubic_elementary κ (balancedDim κ d) (Nat.lt_succ_iff.mp hp)⟩

end BudgetOneEquivalence

end SecantCubic
