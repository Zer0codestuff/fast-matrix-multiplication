import SecantDegree.ThreeTensor

noncomputable section
namespace SecantDegree
open Finset MvPolynomial
open scoped Classical

/-! Matching O_eps(d^3) upper bound on the minimum secant equation degree
in the dense balanced three-tensor regime r = floor(eps * d^2), 0 < eps < 1/3. -/

private instance instFintypeTuples (n k : ℕ) :
    Fintype {f : Fin n → ℕ // ∑ i, f i = k} :=
  Fintype.ofEquiv {f : Fin n → Fin (k + 1) // ∑ i, (f i : ℕ) = k}
    { toFun := fun ⟨f, hf⟩ => ⟨fun i => (f i : ℕ), hf⟩
      invFun := fun ⟨f, hf⟩ => ⟨fun i => ⟨f i, Nat.lt_succ_of_le
        ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hf.le)⟩, hf⟩
      left_inv := fun ⟨f, _⟩ => by apply Subtype.ext; funext i; apply Fin.ext; rfl
      right_inv := fun ⟨f, _⟩ => by apply Subtype.ext; funext i; rfl }

private instance instFintypeDeg {σ : Type} [Fintype σ] (k : ℕ) :
    Fintype {m : σ →₀ ℕ // ∑ i, m i = k} :=
  Fintype.ofEquiv {f : σ → Fin (k + 1) // ∑ i, (f i : ℕ) = k}
    { toFun := fun ⟨f, hf⟩ => ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ)), by
        simpa [Finsupp.equivFunOnFinite] using hf⟩
      invFun := fun ⟨m, hm⟩ => ⟨fun i => ⟨m i, Nat.lt_succ_of_le
        ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hm.le)⟩, hm⟩
      left_inv := fun ⟨f, _⟩ => by
        apply Subtype.ext; funext i; apply Fin.ext; simp [Finsupp.equivFunOnFinite]
      right_inv := fun ⟨m, _⟩ => by
        apply Subtype.ext; ext i; simp [Finsupp.equivFunOnFinite] }

/-- Exact stars-and-bars cardinality of nonnegative integer tuples of length n summing to k. -/
private theorem card_tuples_sum (n k : ℕ) :
    Fintype.card {f : Fin n → ℕ // ∑ i, f i = k} =
      if n = 0 then (if k = 0 then 1 else 0) else Nat.choose (n + k - 1) k := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst hk
      simp only [ite_true]
      have : Unique {f : Fin 0 → ℕ // ∑ i, f i = 0} :=
        ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun ⟨f, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i)⟩
      exact Fintype.card_unique
    · simp only [ite_true, hk, ite_false]
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨_, h⟩ => hk (by simpa using h.symm)⟩
  | succ n ih =>
    simp only [Nat.succ_ne_zero, ite_false]
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.reduceAdd, Nat.add_sub_cancel_left, Nat.choose_self]
      have : Unique {f : Fin 1 → ℕ // ∑ i, f i = k} :=
        ⟨⟨⟨fun _ => k, by simp⟩⟩, fun ⟨f, hf⟩ => by
          apply Subtype.ext
          funext i
          fin_cases i
          simpa using hf⟩
      exact Fintype.card_unique
    · induction k with
      | zero =>
        simp only [Nat.choose_zero_right]
        have : Unique {f : Fin (n + 1) → ℕ // ∑ i, f i = 0} :=
          ⟨⟨⟨fun _ => 0, by simp⟩⟩, fun ⟨f, hf⟩ => by
            apply Subtype.ext
            funext i
            exact Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hf.le)⟩
        exact Fintype.card_unique
      | succ k ihk =>
        let e : {f : Fin (n + 1) → ℕ // ∑ i, f i = k + 1} ≃
            {f : Fin n → ℕ // ∑ i, f i = k + 1} ⊕
            {f : Fin (n + 1) → ℕ // ∑ i, f i = k} :=
          { toFun := fun ⟨f, hf⟩ =>
              if h0 : f 0 = 0 then
                Sum.inl ⟨fun i => f i.succ, by
                  rw [Fin.sum_univ_succ, h0, zero_add] at hf
                  exact hf⟩
              else
                Sum.inr ⟨Function.update f 0 (f 0 - 1), by
                  rw [Fin.sum_univ_succ] at hf ⊢
                  simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
                    Function.update_of_ne]
                  omega⟩
            invFun := fun s =>
              match s with
              | Sum.inl ⟨g, hg⟩ =>
                ⟨Fin.cons 0 g, by rw [Fin.sum_univ_succ]; simpa using hg⟩
              | Sum.inr ⟨g, hg⟩ =>
                ⟨Function.update g 0 (g 0 + 1), by
                  rw [Fin.sum_univ_succ] at hg ⊢
                  simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
                    Function.update_of_ne]
                  omega⟩
            left_inv := fun ⟨f, hf⟩ => by
              by_cases h0 : f 0 = 0
              · simp only [h0, dite_true]
                apply Subtype.ext
                funext i
                refine Fin.cases ?_ (fun j => by simp) i
                simp [h0]
              · simp only [h0, dite_false]
                apply Subtype.ext
                funext i
                refine Fin.cases ?_ (fun j => by simp) i
                simp only [Function.update_self]
                omega
            right_inv := fun s => by
              rcases s with ⟨g, hg⟩ | ⟨g, hg⟩
              · simp
              · have hne : Function.update g 0 (g 0 + 1) 0 ≠ 0 := by simp
                simp only [hne, dite_false]
                congr 1; apply Subtype.ext; funext i
                refine Fin.cases ?_ (fun j => by simp) i
                simp }
        rw [Fintype.card_congr e, Fintype.card_sum, ih (k + 1), ihk, ite_eq_right hn]
        have h1 : n + 1 + (k + 1) - 1 = (n + (k + 1) - 1) + 1 := by omega
        have h2 : n + 1 + k - 1 = n + (k + 1) - 1 := by omega
        rw [h1, h2, Nat.choose_succ_succ', add_comm]

/-- Cardinality of degree-k monomials on a nonempty finite variable set. -/
private theorem card_deg_monomials {σ : Type} [Fintype σ] (hσ : 0 < Fintype.card σ) (k : ℕ) :
    Fintype.card {m : σ →₀ ℕ // ∑ i, m i = k} =
      Nat.choose (Fintype.card σ + k - 1) k := by
  let e1 : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let e : {m : σ →₀ ℕ // ∑ i, m i = k} ≃ {f : Fin (Fintype.card σ) → ℕ // ∑ i, f i = k} :=
    { toFun := fun ⟨m, hm⟩ => ⟨fun j => m (e1.symm j), by
        simpa using (Equiv.sum_comp e1.symm (fun i => m i)).trans hm⟩
      invFun := fun ⟨f, hf⟩ => ⟨Finsupp.equivFunOnFinite.symm (fun i => f (e1 i)), by
        simpa [Finsupp.equivFunOnFinite] using (Equiv.sum_comp e1 f).trans hf⟩
      left_inv := fun ⟨m, _⟩ => by
        apply Subtype.ext; ext i; simp [Finsupp.equivFunOnFinite]
      right_inv := fun ⟨f, _⟩ => by
        apply Subtype.ext; funext j; simp [Finsupp.equivFunOnFinite] }
  rw [Fintype.card_congr e, card_tuples_sum, ite_eq_right (Nat.ne_of_gt hσ)]

/-- Elementary factorial bound 2^(j - 1) <= j! for all j >= 1. -/
private theorem two_pow_pred_le_factorial {j : ℕ} (hj : 1 ≤ j) :
    2 ^ (j - 1) ≤ Nat.factorial j := by
  induction j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have h1 := ih (by omega)
      simp only [Nat.add_sub_cancel] at h1 ⊢
      rw [pow_succ, Nat.factorial_succ]
      nlinarith

/-- Elementary inequality (m + 1)^m <= 3 * m^m for all m >= 1, with zero Real.exp. -/
private theorem succ_pow_le_three_mul {m : ℕ} (hm : 1 ≤ m) :
    (m + 1) ^ m ≤ 3 * m ^ m := by
  have hreal : ((m + 1 : ℕ) : ℝ) ^ m ≤ 3 * (m : ℝ) ^ m := by
    have hmpos : (0 : ℝ) < m := by positivity
    rw [← div_le_iff₀ (pow_pos hmpos m)]
    have hbin : ((m + 1 : ℕ) : ℝ) ^ m / (m : ℝ) ^ m =
        ∑ j ∈ range (m + 1), (Nat.choose m j : ℝ) / (m : ℝ) ^ j := by
      have h1 : ((m + 1 : ℕ) : ℝ) ^ m = ∑ j ∈ range (m + 1), (Nat.choose m j : ℝ) * (m : ℝ) ^ (m - j) := by
        simpa [add_comm, mul_comm] using add_pow (1 : ℝ) (m : ℝ) m
      rw [h1, sum_div]
      refine sum_congr rfl fun j hj => ?_
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hpow : (m : ℝ) ^ m = (m : ℝ) ^ (m - j) * (m : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjle]
      rw [hpow, mul_comm ((m : ℝ) ^ (m - j)), mul_div_mul_right _ _ (pow_ne_zero _ hmpos.ne')]
    rw [hbin]
    have hterm : ∀ j ∈ range (m + 1),
        (Nat.choose m j : ℝ) / (m : ℝ) ^ j ≤
          if j = 0 then 1 else (1 : ℝ) / (2 : ℝ) ^ (j - 1) := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp only [hj0, ite_false]
        have hfac : (Nat.choose m j : ℝ) * (Nat.factorial j : ℝ) ≤ (m : ℝ) ^ j := by
          exact_mod_cast (by
            rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow m j : Nat.choose m j * Nat.factorial j ≤ m ^ j)
        have h2 : ((2 : ℝ) ^ (j - 1)) ≤ (Nat.factorial j : ℝ) := by
          exact_mod_cast two_pow_pred_le_factorial (Nat.pos_of_ne_zero hj0)
        have hdiv : (Nat.choose m j : ℝ) / (m : ℝ) ^ j ≤ 1 / (Nat.factorial j : ℝ) := by
          rw [div_le_div_iff₀ (pow_pos hmpos j) (by positivity)]
          linarith
        exact hdiv.trans (one_div_le_one_div_of_le (by positivity) h2)
    have hsum := sum_le_sum hterm
    have hgeom : (∑ j ∈ range (m + 1), if j = 0 then (1 : ℝ) else 1 / (2 : ℝ) ^ (j - 1)) ≤ 3 := by
      rw [sum_range_succ']
      simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have htail : ∀ t : ℕ, (∑ j ∈ range t, (1 : ℝ) / (2 : ℝ) ^ j) ≤ 2 := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          have hshift : (∑ j ∈ range (t + 1), (1 : ℝ) / (2 : ℝ) ^ j) =
              1 + (1 / 2) * ∑ j ∈ range t, (1 : ℝ) / (2 : ℝ) ^ j := by
            rw [sum_range_succ', pow_zero, div_one, mul_sum, add_comm]
            congr 1
            refine sum_congr rfl fun j _ => ?_
            rw [pow_succ']
            ring
          rw [hshift]
          linarith
      linarith [htail m]
    exact hsum.trans hgeom
  exact_mod_cast hreal

/-- Elementary upper bound m^m <= 3^m * m! for every m : Nat. -/
private theorem pow_self_le_three_pow_mul_factorial (m : ℕ) :
    m ^ m ≤ 3 ^ m * Nat.factorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ n =>
      have h1 := succ_pow_le_three_mul (m := n + 1) (by omega)
      rw [pow_succ (n + 2) (n + 1), pow_succ 3 (n + 1), Nat.factorial_succ]
      calc (n + 2) ^ (n + 1) * (n + 2)
          ≤ (3 * (n + 1) ^ (n + 1)) * (n + 2) := Nat.mul_le_mul_right _ h1
        _ ≤ (3 * (3 ^ (n + 1) * Nat.factorial (n + 1))) * (n + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ih)
        _ = 3 ^ (n + 1) * 3 * ((n + 2) * Nat.factorial (n + 1)) := by ring

/-- Lower bound C^(n - 1) <= choose (n + C * n - 1) (C * n) for n >= 1. -/
private theorem choose_lower_bound {n C : ℕ} (hn : 1 ≤ n) :
    C ^ (n - 1) ≤ Nat.choose (n + C * n - 1) (C * n) := by
  have hsym : Nat.choose (n + C * n - 1) (C * n) = Nat.choose (n + C * n - 1) (n - 1) := by
    have hle : C * n ≤ n + C * n - 1 := by omega
    rw [← Nat.choose_symm hle]
    congr 1; omega
  rw [hsym]
  have h1 : (C * n) ^ (n - 1) ≤ (n - 1).factorial * Nat.choose (n + C * n - 1) (n - 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have hprod : ∀ t : ℕ, (C * n) ^ t ≤ Nat.descFactorial (C * n + t) t := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [show C * n + (t + 1) = (C * n + t) + 1 by omega, Nat.succ_descFactorial_succ, pow_succ]
        have hstep : C * n ≤ C * n + t + 1 := by omega
        calc (C * n) ^ t * (C * n)
            ≤ Nat.descFactorial (C * n + t) t * (C * n) := Nat.mul_le_mul_right _ iht
          _ ≤ Nat.descFactorial (C * n + t) t * (C * n + t + 1) := Nat.mul_le_mul_left _ hstep
          _ = (C * n + t + 1) * Nat.descFactorial (C * n + t) t := by ring
    have hrew : n + C * n - 1 = C * n + (n - 1) := by omega
    rw [hrew]
    exact hprod (n - 1)
  have hfac : (n - 1).factorial ≤ n ^ (n - 1) := by
    calc (n - 1).factorial ≤ (n - 1) ^ (n - 1) := Nat.factorial_le_pow (n - 1)
      _ ≤ n ^ (n - 1) := Nat.pow_le_pow_left (Nat.sub_le n 1) (n - 1)
  have h2 : C ^ (n - 1) * n ^ (n - 1) ≤
      n ^ (n - 1) * Nat.choose (n + C * n - 1) (n - 1) := by
    rw [← mul_pow]
    exact h1.trans (Nat.mul_le_mul_right _ hfac)
  rw [mul_comm (C ^ (n - 1))] at h2
  exact Nat.le_of_mul_le_mul_left h2 (pow_pos (by omega) _)

/-- Upper bound M^M * choose (M + k) M <= (3 * (k + M))^M for all M, k. -/
private theorem choose_upper_bound (M k : ℕ) :
    M ^ M * Nat.choose (M + k) M ≤ (3 * (k + M)) ^ M := by
  have h1 : M.factorial * Nat.choose (M + k) M ≤ (k + M) ^ M := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, add_comm M k]
    exact Nat.descFactorial_le_pow (k + M) M
  calc M ^ M * Nat.choose (M + k) M
      ≤ (3 ^ M * M.factorial) * Nat.choose (M + k) M :=
        Nat.mul_le_mul_right _ (pow_self_le_three_pow_mul_factorial M)
    _ = 3 ^ M * (M.factorial * Nat.choose (M + k) M) := by ring
    _ ≤ 3 ^ M * (k + M) ^ M := Nat.mul_le_mul_left _ h1
    _ = (3 * (k + M)) ^ M := by rw [mul_pow]

/-- Key strict binomial dimension inequality for the dense regime 0 < eps < 1/3. -/
private theorem dense_dim_gap {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ (C d₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ d ≥ d₀,
      let n := d ^ 3
      let r := ⌊ε * (d : ℝ) ^ 2⌋₊
      let k := C * n
      0 < r ∧ (Nat.choose (d * r + k - 1) k) ^ 3 < Nat.choose (n + k - 1) k := by
  have hgap : 0 < 1 - 3 * ε := by linarith
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / (1 - 3 * ε))
  have hb1 : 1 ≤ b := by
    have hgt : (1 : ℝ) < b := lt_of_le_of_lt ((one_le_div hgap).mpr (by linarith)) hb
    exact_mod_cast hgt.le
  have hbε : 3 * ε * (b : ℝ) ≤ (b : ℝ) - 1 := by
    have h1 := (div_lt_iff₀ hgap).mp hb
    linarith
  obtain ⟨C, hC⟩ := exists_nat_gt (2 * (12 / ε) ^ (b - 1))
  have hC1 : 1 ≤ C := by
    have h12 : (1 : ℝ) ≤ 12 / ε := (one_le_div hε0).mpr (by linarith)
    have hp : (1 : ℝ) ≤ (12 / ε) ^ (b - 1) := one_le_pow₀ h12
    have hgt : (1 : ℝ) < C := by linarith
    exact_mod_cast hgt.le
  obtain ⟨d₁, hd₁⟩ := exists_nat_gt (2 / ε)
  let d₀ := max (max d₁ 2) (b * C + 2)
  refine ⟨C, d₀, by omega, by omega, ?_⟩
  intro d hd
  have hd_ge_d1 : d₁ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : 2 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hdbC : b * C + 2 ≤ d := le_trans (le_max_right _ _) hd
  let n := d ^ 3
  let r := ⌊ε * (d : ℝ) ^ 2⌋₊
  let k := C * n
  have hn1 : 1 ≤ n := Nat.one_le_pow 3 d (by omega)
  have hd_real : 2 / ε < (d : ℝ) := lt_of_lt_of_le hd₁ (by exact_mod_cast hd_ge_d1)
  have hεd : 2 < ε * (d : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε0).mp hd_real
  have hεd2 : 2 ≤ ε * (d : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    nlinarith
  have hr_pos : 0 < r := by
    have : 2 ≤ r := Nat.le_floor hεd2
    omega
  refine ⟨hr_pos, ?_⟩
  let M := ⌊ε * (n : ℝ)⌋₊
  have hM_ge : (ε / 2) * (n : ℝ) ≤ (M : ℝ) := by
    have h1 : ε * (n : ℝ) - 1 < (M : ℝ) := by
      have := Nat.lt_floor_add_one (ε * (n : ℝ))
      linarith
    have h2 : 1 ≤ (ε / 2) * (n : ℝ) := by
      have : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
        have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        nlinarith
      have : (n : ℝ) = (d : ℝ) ^ 3 := by push_cast [n]; rfl
      rw [this]
      nlinarith
    linarith
  have hM_le : (M : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
    exact_mod_cast this
  have hdr_le_M : d * r ≤ M := by
    apply Nat.le_floor
    have hr_le : (r : ℝ) ≤ ε * (d : ℝ) ^ 2 := Nat.floor_le (by positivity)
    have hcast : ((d * r : ℕ) : ℝ) = (d : ℝ) * (r : ℝ) := by push_cast; rfl
    have hn_cast : (n : ℝ) = (d : ℝ) ^ 3 := by push_cast [n]; rfl
    rw [hcast, hn_cast]
    nlinarith
  have hmono : Nat.choose (d * r + k - 1) k ≤ Nat.choose (M + k) M := by
    have h1 : Nat.choose (d * r + k - 1) k ≤ Nat.choose (M + k) k :=
      Nat.choose_le_choose k (by omega)
    have h2 : Nat.choose (M + k) k = Nat.choose (M + k) M := by
      rw [← Nat.choose_symm (Nat.le_add_left k M)]
      simp
    exact h1.trans_eq h2
  have hup_real : (Nat.choose (M + k) M : ℝ) ≤ (6 * ((C : ℝ) + 1) / ε) ^ M := by
    have h0 : ((M : ℝ) ^ M) * (Nat.choose (M + k) M : ℝ) ≤ (3 * ((k : ℝ) + (M : ℝ))) ^ M := by
      exact_mod_cast choose_upper_bound M k
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hdiv : (Nat.choose (M + k) M : ℝ) ≤ ((3 * ((k : ℝ) + (M : ℝ))) / (M : ℝ)) ^ M := by
      rw [div_pow, le_div_iff₀ (pow_pos hMposR M), mul_comm]
      exact h0
    refine hdiv.trans (pow_le_pow_left₀ (by positivity) ?_ M)
    have hkm : (k : ℝ) + (M : ℝ) ≤ ((C : ℝ) + 1) * (n : ℝ) := by
      have hk_cast : (k : ℝ) = (C : ℝ) * (n : ℝ) := by push_cast [k]; rfl
      rw [hk_cast]
      nlinarith
    have hnum : 3 * ((k : ℝ) + (M : ℝ)) ≤ 3 * ((C : ℝ) + 1) * (n : ℝ) := by linarith
    have hbase : 3 * ((k : ℝ) + (M : ℝ)) / (M : ℝ) ≤
        (3 * ((C : ℝ) + 1) * (n : ℝ)) / ((ε / 2) * (n : ℝ)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hM_ge
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hsimp : (3 * ((C : ℝ) + 1) * (n : ℝ)) / ((ε / 2) * (n : ℝ)) = 6 * ((C : ℝ) + 1) / ε := by
      field_simp
      ring
    rwa [hsimp] at hbase
  have hbase_ge1 : (1 : ℝ) ≤ 6 * ((C : ℝ) + 1) / ε := by
    rw [le_div_iff₀ hε0]
    have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC1
    linarith
  have h3Mb : 3 * M * b ≤ (b - 1) * n := by
    have h1 : ((3 * M * b : ℕ) : ℝ) ≤ (((b - 1) * n : ℕ) : ℝ) := by
      have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub hb1]; simp
      push_cast
      rw [hcast]
      calc 3 * (M : ℝ) * (b : ℝ)
          ≤ 3 * (ε * (n : ℝ)) * (b : ℝ) := by nlinarith
        _ = (3 * ε * (b : ℝ)) * (n : ℝ) := by ring
        _ ≤ ((b : ℝ) - 1) * (n : ℝ) := by nlinarith
    exact_mod_cast h1
  have hstep_base : (6 * ((C : ℝ) + 1) / ε) ^ (b - 1) < (C : ℝ) ^ b / 2 := by
    have hC1R : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC1
    have h1 : 6 * ((C : ℝ) + 1) / ε ≤ (12 / ε) * (C : ℝ) := by
      have : 6 * ((C : ℝ) + 1) ≤ 12 * (C : ℝ) := by linarith
      calc 6 * ((C : ℝ) + 1) / ε ≤ 12 * (C : ℝ) / ε := div_le_div_of_nonneg_right this hε0.le
        _ = (12 / ε) * (C : ℝ) := by ring
    have h2 : (6 * ((C : ℝ) + 1) / ε) ^ (b - 1) ≤ (12 / ε) ^ (b - 1) * (C : ℝ) ^ (b - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 (b - 1)
    have h3 : (12 / ε) ^ (b - 1) * (C : ℝ) ^ (b - 1) < ((C : ℝ) / 2) * (C : ℝ) ^ (b - 1) := by
      have hhalf : (12 / ε) ^ (b - 1) < (C : ℝ) / 2 := by linarith
      exact mul_lt_mul_of_pos_right hhalf (by positivity)
    have h4 : ((C : ℝ) / 2) * (C : ℝ) ^ (b - 1) = (C : ℝ) ^ b / 2 := by
      have hpow : (C : ℝ) * (C : ℝ) ^ (b - 1) = (C : ℝ) ^ b := by
        rw [← pow_succ', Nat.sub_add_cancel hb1]
      linarith [show ((C : ℝ) / 2) * (C : ℝ) ^ (b - 1) = ((C : ℝ) * (C : ℝ) ^ (b - 1)) / 2 by ring]
    linarith
  have h2n : (C : ℝ) ^ b < (2 : ℝ) ^ n := by
    have hCb_le : C ^ b < 2 ^ n := by
      have h2C : C < 2 ^ C := Nat.lt_two_pow_self
      have h1 : C ^ b ≤ (2 ^ C) ^ b := Nat.pow_le_pow_left h2C.le b
      rw [← pow_mul] at h1
      have hlt : C * b < n := by
        have : d ≤ n := by
          calc d = d * 1 := by ring
            _ ≤ d * d ^ 2 := Nat.mul_le_mul_left d (Nat.one_le_pow 2 d (by omega))
            _ = d ^ 3 := by ring
        have : C * b = b * C := mul_comm C b
        omega
      exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by omega : 1 < 2) hlt)
    exact_mod_cast hCb_le
  have hpow_strict : ((Nat.choose (M + k) M : ℝ) ^ 3) ^ b < ((C : ℝ) ^ (n - 1)) ^ b := by
    have hL : ((Nat.choose (M + k) M : ℝ) ^ 3) ^ b ≤
        ((6 * ((C : ℝ) + 1) / ε) ^ (b - 1)) ^ n := by
      calc ((Nat.choose (M + k) M : ℝ) ^ 3) ^ b
          ≤ (((6 * ((C : ℝ) + 1) / ε) ^ M) ^ 3) ^ b :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hup_real 3) b
        _ = (6 * ((C : ℝ) + 1) / ε) ^ (3 * M * b) := by
            rw [← pow_mul, ← pow_mul]
            congr 1; ring
        _ ≤ (6 * ((C : ℝ) + 1) / ε) ^ ((b - 1) * n) :=
            pow_le_pow_right₀ hbase_ge1 h3Mb
        _ = ((6 * ((C : ℝ) + 1) / ε) ^ (b - 1)) ^ n := by rw [pow_mul]
    have hmid : ((6 * ((C : ℝ) + 1) / ε) ^ (b - 1)) ^ n < ((C : ℝ) ^ b / 2) ^ n :=
      pow_lt_pow_left₀ hstep_base (by positivity) (by omega : n ≠ 0)
    have hR : ((C : ℝ) ^ b / 2) ^ n < ((C : ℝ) ^ (n - 1)) ^ b := by
      rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      have heq : ((C : ℝ) ^ b) ^ n = ((C : ℝ) ^ (n - 1)) ^ b * (C : ℝ) ^ b := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        have := Nat.sub_add_cancel hn1
        calc b * n = b * (n - 1 + 1) := by rw [this]
          _ = (n - 1) * b + b := by ring
      rw [heq]
      exact mul_lt_mul_of_pos_left h2n (by positivity)
    exact lt_of_le_of_lt hL (hmid.trans hR)
  have hreal_lt : (Nat.choose (M + k) M : ℝ) ^ 3 < (C : ℝ) ^ (n - 1) := by
    by_contra! hge
    exact hpow_strict.not_ge (pow_le_pow_left₀ (by positivity) hge b)
  have hnat_lt : (Nat.choose (M + k) M) ^ 3 < C ^ (n - 1) := by exact_mod_cast hreal_lt
  have hlow := choose_lower_bound (n := n) (C := C) hn1
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hmono 3) (hnat_lt.trans_le hlow)

/-- Balanced three-tensor parameter substitution polynomial for rank r. -/
private def paramSubst (d r : ℕ) :
    Poly (fun _ : Fin 3 => d) →ₐ[ℂ] MvPolynomial (Fin 3 × Fin d × Fin r) ℂ :=
  aeval fun a => ∑ t : Fin r,
    X (0, a 0, t) * X (1, a 1, t) * X (2, a 2, t)

/-- Mode-wise total degree of a monomial in the 3*d*r parameter variables. -/
private def modeDeg (d r : ℕ) (m : (Fin 3 × Fin d × Fin r) →₀ ℕ) (c : Fin 3) : ℕ :=
  ∑ p : Fin d × Fin r, m (c, p)

private theorem modeDeg_add (d r : ℕ) (m₁ m₂ : (Fin 3 × Fin d × Fin r) →₀ ℕ) (c : Fin 3) :
    modeDeg d r (m₁ + m₂) c = modeDeg d r m₁ c + modeDeg d r m₂ c := by
  simp [modeDeg, Finset.sum_add_distrib]

private theorem support_C_eq_zero {σ : Type} {a : ℂ} {m : σ →₀ ℕ}
    (hm : m ∈ (C a : MvPolynomial σ ℂ).support) : m = 0 := by
  by_contra hne
  rw [mem_support_iff, coeff_C, ite_eq_right hne] at hm
  exact hm rfl

private theorem paramSubst_modeDeg {d r k : ℕ} {p : Poly (fun _ : Fin 3 => d)}
    (hp : p.IsHomogeneous k) :
    ∀ m ∈ (paramSubst d r p).support, ∀ c : Fin 3, modeDeg d r m c = k := by
  have hgen : ∀ a : BasisIdx (fun _ : Fin 3 => d),
      ∀ m ∈ (paramSubst d r (X a)).support, ∀ c : Fin 3, modeDeg d r m c = 1 := by
    intro a m hm c
    have hsub : (paramSubst d r (X a)).support ⊆
        (univ : Finset (Fin r)).biUnion fun t =>
          (X (0, a 0, t) * X (1, a 1, t) * X (2, a 2, t) :
            MvPolynomial (Fin 3 × Fin d × Fin r) ℂ).support := by
      rw [paramSubst, aeval_X]
      exact MvPolynomial.support_sum
    obtain ⟨t, _, ht⟩ := mem_biUnion.mp (hsub hm)
    have hmon : (X (0, a 0, t) * X (1, a 1, t) * X (2, a 2, t) :
        MvPolynomial (Fin 3 × Fin d × Fin r) ℂ) =
        monomial (Finsupp.single (0, a 0, t) 1 + Finsupp.single (1, a 1, t) 1 +
          Finsupp.single (2, a 2, t) 1) 1 := by
      simp [X]
    rw [hmon] at ht
    have hmeq : m = Finsupp.single (0, a 0, t) 1 + Finsupp.single (1, a 1, t) 1 +
        Finsupp.single (2, a 2, t) 1 := by
      have := MvPolynomial.support_monomial_subset ht
      simpa using this
    subst hmeq
    fin_cases c <;> simp [modeDeg, Finsupp.single_apply]
  have hmul : ∀ {q₁ q₂ : MvPolynomial (Fin 3 × Fin d × Fin r) ℂ} {k₁ k₂ : ℕ},
      (∀ m ∈ q₁.support, ∀ c, modeDeg d r m c = k₁) →
      (∀ m ∈ q₂.support, ∀ c, modeDeg d r m c = k₂) →
      ∀ m ∈ (q₁ * q₂).support, ∀ c, modeDeg d r m c = k₁ + k₂ := by
    intro q₁ q₂ k₁ k₂ h1 h2 m hm c
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul q₁ q₂ hm)
    rw [modeDeg_add, h1 m₁ hm₁ c, h2 m₂ hm₂ c]
  have hpow : ∀ (a : BasisIdx (fun _ : Fin 3 => d)) (e : ℕ),
      ∀ m ∈ (paramSubst d r (X a ^ e)).support, ∀ c, modeDeg d r m c = e := by
    intro a e
    induction e with
    | zero =>
      intro m hm c
      have hm' : m ∈ (C (1 : ℂ) : MvPolynomial (Fin 3 × Fin d × Fin r) ℂ).support := by
        simpa [paramSubst] using hm
      have h1 : m = 0 := support_C_eq_zero hm'
      subst h1; simp [modeDeg]
    | succ e ihe =>
      intro m hm c
      rw [pow_succ, map_mul] at hm
      exact hmul ihe (hgen a) m hm c
  have hmono : ∀ (s : BasisIdx (fun _ : Fin 3 => d) →₀ ℕ) (coeff : ℂ),
      (∑ i, s i = k) →
      ∀ m ∈ (paramSubst d r (monomial s coeff)).support, ∀ c, modeDeg d r m c = k := by
    intro s coeff hs
    have hmon_eq : monomial s coeff = C coeff * ∏ i : BasisIdx (fun _ : Fin 3 => d), X i ^ s i := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    rw [hmon_eq, map_mul, map_prod]
    have hprod_deg : ∀ (U : Finset (BasisIdx (fun _ : Fin 3 => d))),
        ∀ m ∈ (∏ i ∈ U, paramSubst d r (X i ^ s i)).support,
          ∀ c, modeDeg d r m c = ∑ i ∈ U, s i := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro m hm c
        have hm' : m ∈ (C (1 : ℂ) : MvPolynomial (Fin 3 × Fin d × Fin r) ℂ).support := by
          simpa using hm
        have h1 : m = 0 := support_C_eq_zero hm'
        subst h1; simp [modeDeg]
      | @insert a U ha ihU =>
        intro m hm c
        rw [prod_insert ha] at hm
        rw [sum_insert ha]
        exact hmul (hpow a (s a)) ihU m hm c
    intro m hm c
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    have hm10 : m₁ = 0 := by
      have hm1' : m₁ ∈ (C coeff : MvPolynomial (Fin 3 × Fin d × Fin r) ℂ).support := by
        simpa [paramSubst] using hm₁
      exact support_C_eq_zero hm1'
    subst hm10
    rw [zero_add]
    exact (hprod_deg univ m₂ hm₂ c).trans hs
  intro m hm c
  rw [p.as_sum, map_sum] at hm
  obtain ⟨s, hs, hms⟩ := mem_biUnion.mp (MvPolynomial.support_sum hm)
  exact hmono s (p.coeff s) (support_degree hp hs) m hms c

/-- Evaluating paramSubst p on rank-1 factor data reproduces eval on secantMap. -/
private theorem paramSubst_eval {d r : ℕ} (p : Poly (fun _ : Fin 3 => d))
    (z : Fin r → ℂ) (v : Fin r → Factors (fun _ : Fin 3 => d)) :
    let val : (Fin 3 × Fin d × Fin r) → ℂ := fun ⟨c, i, t⟩ =>
      if c = 0 then z t * v t 0 i else v t c i
    eval val (paramSubst d r p) = eval (secantMap (fun _ : Fin 3 => d) r z v) p := by
  intro val
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [paramSubst]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, map_mul, hp, paramSubst, aeval_X, eval_X]
    congr 1
    simp only [map_sum, map_mul, eval_X, secantMap, rankOne, Fin.prod_univ_three, val]
    refine sum_congr rfl fun t _ => ?_
    simp [mul_assoc]

/-- Matching dense-regime upper bound: for 0 < eps < 1/3, there is C_eps > 0 such that
for all sufficiently large d, there exists a nonzero secant equation at r = floor(eps * d^2)
of degree C_eps * d^3. -/
theorem dense_upper_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ (C d₀ : ℕ), 0 < C ∧ ∀ d ≥ d₀,
      ∃ p : Poly (fun _ : Fin 3 => d), p ≠ 0 ∧
        Equation (fun _ : Fin 3 => d) ⌊ε * (d : ℝ) ^ 2⌋₊ (C * d ^ 3) p := by
  obtain ⟨C, d₀, hC, hd₀, hgap⟩ := dense_dim_gap hε0 hε1
  refine ⟨C, d₀, hC, ?_⟩
  intro d hd
  obtain ⟨hr_pos, hdim_lt⟩ := hgap d hd
  let r := ⌊ε * (d : ℝ) ^ 2⌋₊
  let k := C * d ^ 3
  let Idom := {m : BasisIdx (fun _ : Fin 3 => d) →₀ ℕ // ∑ i, m i = k}
  let Icod := {m : (Fin 3 × Fin d × Fin r) →₀ ℕ // ∀ c : Fin 3, modeDeg d r m c = k}
  have hd_pos : 0 < d := by omega
  have hcard_basis : Fintype.card (BasisIdx (fun _ : Fin 3 => d)) = d ^ 3 := by
    simp [BasisIdx, pow_succ]
  have hcard_dom : Fintype.card Idom = Nat.choose (d ^ 3 + k - 1) k := by
    have hpos : 0 < Fintype.card (BasisIdx (fun _ : Fin 3 => d)) := by rw [hcard_basis]; positivity
    simpa [hcard_basis] using card_deg_monomials hpos k
  let e_cod : Icod ≃ (Fin 3 → {m : (Fin d × Fin r) →₀ ℕ // ∑ i, m i = k}) :=
    { toFun := fun ⟨m, hm⟩ c =>
        ⟨Finsupp.equivFunOnFinite.symm (fun p => m (c, p)), by
          simpa [Finsupp.equivFunOnFinite, modeDeg] using hm c⟩
      invFun := fun g =>
        ⟨Finsupp.equivFunOnFinite.symm (fun ⟨c, p⟩ => (g c).val p), by
          intro c
          simpa [Finsupp.equivFunOnFinite, modeDeg] using (g c).property⟩
      left_inv := fun ⟨m, _⟩ => by
        apply Subtype.ext; ext ⟨c, p⟩; simp [Finsupp.equivFunOnFinite]
      right_inv := fun g => by
        funext c; apply Subtype.ext; ext p; simp [Finsupp.equivFunOnFinite] }
  let : Fintype Icod := Fintype.ofEquiv _ e_cod.symm
  have hcard_cod : Fintype.card Icod = (Nat.choose (d * r + k - 1) k) ^ 3 := by
    rw [Fintype.card_congr e_cod, Fintype.card_fun, Fintype.card_fin]
    have hpos : 0 < Fintype.card (Fin d × Fin r) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_pos hd_pos hr_pos
    have h1 := card_deg_monomials hpos k
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    rw [h1]
  let polyOf : (Idom → ℂ) →ₗ[ℂ] Poly (fun _ : Fin 3 => d) :=
    { toFun := fun c => ∑ m : Idom, monomial m.val (c m)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sum, smul_monomial] }
  have hpoly_hom : ∀ c : Idom → ℂ, (polyOf c).IsHomogeneous k := by
    intro c
    apply IsHomogeneous.sum
    intro m _
    apply isHomogeneous_monomial
    rw [Finsupp.degree_eq_sum]
    exact m.property
  have hpoly_inj : Function.Injective polyOf := by
    intro c₁ c₂ h
    funext m
    have hc := congrArg (fun p => p.coeff m.val) h
    simp only [polyOf, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial] at hc
    simp only [Subtype.val_inj, sum_ite_eq, mem_univ, ite_true] at hc
    exact hc
  let coeffMap : (Idom → ℂ) →ₗ[ℂ] (Icod → ℂ) :=
    { toFun := fun c m => (paramSubst d r (polyOf c)).coeff m.val
      map_add' := fun c₁ c₂ => by
        funext m; simp [map_add]
      map_smul' := fun a c => by
        funext m; simp [map_smul] }
  have hfin_lt : Module.finrank ℂ (Icod → ℂ) < Module.finrank ℂ (Idom → ℂ) := by
    rw [Module.finrank_pi, Module.finrank_pi, hcard_cod, hcard_dom]
    exact hdim_lt
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker coeffMap) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker coeffMap
    have hle := Submodule.finrank_le (LinearMap.range coeffMap)
    omega
  have hker_ne : LinearMap.ker coeffMap ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨c, hc_ker_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hc_ker : coeffMap c = 0 := LinearMap.mem_ker.mp hc_ker_mem
  refine ⟨polyOf c, fun h0 => hc_ne (hpoly_inj (h0.trans (map_zero polyOf).symm)),
    hpoly_hom c, ?_⟩
  rw [closure_iff]
  intro z v
  have hsubst0 : paramSubst d r (polyOf c) = 0 := by
    ext m
    by_cases hm : m ∈ (paramSubst d r (polyOf c)).support
    · have hmd : ∀ c' : Fin 3, modeDeg d r m c' = k :=
        paramSubst_modeDeg (hpoly_hom c) m hm
      have h0 := congrFun hc_ker ⟨m, hmd⟩
      simpa [coeffMap] using h0
    · change (paramSubst d r (polyOf c)).coeff m = 0
      by_contra hne
      exact hm (mem_support_iff.mpr hne)
  dsimp only
  rw [← paramSubst_eval (polyOf c) z v, hsubst0, map_zero]

/-- Combined sharp dense-regime theorem: at r = floor(eps * d^2) (0 < eps < 1/3),
no nonzero equation exists below floor(r^2 / (64 * d)) = Omega_eps(d^3), while
a nonzero equation does exist at C_eps * d^3. -/
theorem sharp_dense_cubic {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ (C d₀ : ℕ), 0 < C ∧ ∀ d ≥ d₀,
      let r := ⌊ε * (d : ℝ) ^ 2⌋₊
      (∀ k ≤ r ^ 2 / (64 * d), NoEquation (fun _ : Fin 3 => d) r k) ∧
      ∃ p : Poly (fun _ : Fin 3 => d), p ≠ 0 ∧
        Equation (fun _ : Fin 3 => d) r (C * d ^ 3) p := by
  obtain ⟨C, d₀, hC, hup⟩ := dense_upper_bound hε0 hε1
  refine ⟨C, max d₀ 1, hC, ?_⟩
  intro d hd
  have hd_pos : 0 < d := by omega
  have hr_le : ⌊ε * (d : ℝ) ^ 2⌋₊ ≤ d ^ 2 := by
    have h1 : (⌊ε * (d : ℝ) ^ 2⌋₊ : ℝ) ≤ (d : ℝ) ^ 2 := by
      have := Nat.floor_le (show 0 ≤ ε * (d : ℝ) ^ 2 by positivity)
      nlinarith
    exact_mod_cast h1
  exact ⟨fun k hk => three_tensor (fun _ : Fin 3 => d) hd_pos (fun _ => le_rfl) hr_le hk,
    hup d (le_trans (le_max_left _ _) hd)⟩

end SecantDegree
