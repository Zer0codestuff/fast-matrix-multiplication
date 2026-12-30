import SecantCubic.CyclicBasis


noncomputable section

namespace SecantCubic.Cyclic

open Finset Matrix MvPolynomial
open scoped Kronecker Classical

/-- Lexicographic degree extraction: coefficient of `(A, B) ∈ ℕ × ℕ` in `q`. -/
def coeffAt (t : ℕ) (ht : 1 ≤ t) (q : Fin t × Fin t → RatPoly2) (p : ℕ × ℕ) : ℂ :=
  (q (⟨p.1 % t, Nat.mod_lt _ ht⟩, ⟨p.2 % t, Nat.mod_lt _ ht⟩)).coeff
    (Finsupp.single 0 (p.1 / t) + Finsupp.single 1 (p.2 / t))

def suppLex (t : ℕ) (q : Fin t × Fin t → RatPoly2) : Finset (Lex (ℕ × ℕ)) :=
  (univ : Finset (Fin t × Fin t)).biUnion fun ab =>
    (q ab).support.image fun m => toLex (t * m 0 + ab.1.val, t * m 1 + ab.2.val)

theorem mem_suppLex_iff {t : ℕ} (ht : 1 ≤ t) (q : Fin t × Fin t → RatPoly2) (p : ℕ × ℕ) :
    toLex p ∈ suppLex t q ↔ coeffAt t ht q p ≠ 0 := by
  unfold suppLex coeffAt
  simp only [mem_biUnion, mem_univ, true_and, mem_image, MvPolynomial.mem_support_iff]
  constructor
  · rintro ⟨⟨a, b⟩, m, hm, heq⟩
    have hp := congrArg ofLex heq
    have hp1 : p.1 = t * m 0 + a.val := (congrArg Prod.fst hp).symm
    have hp2 : p.2 = t * m 1 + b.val := (congrArg Prod.snd hp).symm
    have ha : ⟨p.1 % t, Nat.mod_lt _ ht⟩ = a := Fin.ext (by change p.1 % t = a.val; rw [hp1, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt])
    have hb : ⟨p.2 % t, Nat.mod_lt _ ht⟩ = b := Fin.ext (by change p.2 % t = b.val; rw [hp2, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt])
    have hdiv1 : p.1 / t = m 0 := by rw [hp1, Nat.mul_add_div ht, Nat.div_eq_of_lt a.isLt, add_zero]
    have hdiv2 : p.2 / t = m 1 := by rw [hp2, Nat.mul_add_div ht, Nat.div_eq_of_lt b.isLt, add_zero]
    have hm_eq : Finsupp.single 0 (p.1 / t) + Finsupp.single 1 (p.2 / t) = m := by
      ext i; fin_cases i <;> simp [hdiv1, hdiv2]
    rw [ha, hb, hm_eq]
    exact hm
  · intro hne
    refine ⟨(⟨p.1 % t, Nat.mod_lt _ ht⟩, ⟨p.2 % t, Nat.mod_lt _ ht⟩),
      Finsupp.single 0 (p.1 / t) + Finsupp.single 1 (p.2 / t), hne, ?_⟩
    apply congrArg toLex
    ext
    · simp [Nat.div_add_mod]
    · simp [Nat.div_add_mod]

private theorem quotient_carry {t : ℕ} (ht : 1 ≤ t) (u v : ℕ) :
    u / t + v / t + (u % t + v % t) / t = (u + v) / t := by
  apply Nat.eq_of_mul_eq_mul_left ht
  have hm := Nat.div_add_mod (u % t + v % t) t
  rw [← Nat.add_mod] at hm
  linarith [Nat.div_add_mod u t, Nat.div_add_mod v t, Nat.div_add_mod (u + v) t]

/-- No zero divisors in the polynomial coordinate ring `(mulPoly t ht)`:
proved by the unique lexicographically maximal exponent pair in `ℕ × ℕ`! -/
theorem mulPoly_ne_zero {t : ℕ} (ht : 1 ≤ t) {q₁ q₂ : Fin t × Fin t → RatPoly2}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) : mulPoly t ht q₁ q₂ ≠ 0 := by
  have hne₁ : (suppLex t q₁).Nonempty := by
    obtain ⟨ab, hab⟩ := Function.ne_iff.mp hq₁
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hab
    exact ⟨toLex (t * m 0 + ab.1.val, t * m 1 + ab.2.val),
      mem_biUnion.mpr ⟨ab, mem_univ _, mem_image.mpr ⟨m, hm, rfl⟩⟩⟩
  have hne₂ : (suppLex t q₂).Nonempty := by
    obtain ⟨ab, hab⟩ := Function.ne_iff.mp hq₂
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hab
    exact ⟨toLex (t * m 0 + ab.1.val, t * m 1 + ab.2.val),
      mem_biUnion.mpr ⟨ab, mem_univ _, mem_image.mpr ⟨m, hm, rfl⟩⟩⟩
  let M₁ := (suppLex t q₁).max' hne₁
  let M₂ := (suppLex t q₂).max' hne₂
  let p₁ : ℕ × ℕ := ofLex M₁
  let p₂ : ℕ × ℕ := ofLex M₂
  have hp₁_ne : coeffAt t ht q₁ p₁ ≠ 0 := (mem_suppLex_iff ht q₁ p₁).mp (Finset.max'_mem _ hne₁)
  have hp₂_ne : coeffAt t ht q₂ p₂ ≠ 0 := (mem_suppLex_iff ht q₂ p₂).mp (Finset.max'_mem _ hne₂)
  have hmax₁ : ∀ p : ℕ × ℕ, coeffAt t ht q₁ p ≠ 0 → toLex p ≤ M₁ := fun p hp =>
    Finset.le_max' _ _ ((mem_suppLex_iff ht q₁ p).mpr hp)
  have hmax₂ : ∀ p : ℕ × ℕ, coeffAt t ht q₂ p ≠ 0 → toLex p ≤ M₂ := fun p hp =>
    Finset.le_max' _ _ ((mem_suppLex_iff ht q₂ p).mpr hp)
  -- Show `coeffAt t ht (mulPoly t ht q₁ q₂) (p₁.1 + p₂.1, p₁.2 + p₂.2) ≠ 0`!
  let pSum : ℕ × ℕ := (p₁.1 + p₂.1, p₁.2 + p₂.2)
  have hcoeff_prod :
      coeffAt t ht (mulPoly t ht q₁ q₂) pSum =
      (ζC t) ^ ((p₁.2 % t) * (p₂.1 % t)) * coeffAt t ht q₁ p₁ * coeffAt t ht q₂ p₂ := by
    let e₀ : Fin t := ⟨pSum.1 % t, Nat.mod_lt _ ht⟩
    let f₀ : Fin t := ⟨pSum.2 % t, Nat.mod_lt _ ht⟩
    let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (pSum.1 / t) + Finsupp.single 1 (pSum.2 / t)
    change (mulPoly t ht q₁ q₂ (e₀, f₀)).coeff m₀ = _
    simp only [mulPoly, MvPolynomial.coeff_sum]
    let a₁ : Fin t := ⟨p₁.1 % t, Nat.mod_lt _ ht⟩
    let b₁ : Fin t := ⟨p₁.2 % t, Nat.mod_lt _ ht⟩
    let c₂ : Fin t := ⟨p₂.1 % t, Nat.mod_lt _ ht⟩
    let d₂ : Fin t := ⟨p₂.2 % t, Nat.mod_lt _ ht⟩
    -- Compute the `(a, b, c, d)` term of the coefficient at `m₀`:
    have hterm_val : ∀ a b c d : Fin t,
        (if (a.val + c.val) % t = e₀.val ∧ (b.val + d.val) % t = f₀.val then
          C ((ζC t) ^ (b.val * c.val)) * (X 0 : RatPoly2) ^ ((a.val + c.val) / t) *
            (X 1 : RatPoly2) ^ ((b.val + d.val) / t) * q₁ (a, b) * q₂ (c, d)
        else 0).coeff m₀ =
        if (a.val + c.val) % t = e₀.val ∧ (b.val + d.val) % t = f₀.val then
          if a = a₁ ∧ b = b₁ ∧ c = c₂ ∧ d = d₂ then
            (ζC t) ^ (b₁.val * c₂.val) * coeffAt t ht q₁ p₁ * coeffAt t ht q₂ p₂
          else 0
        else 0 := by
      intro a b c d
      by_cases hmod : (a.val + c.val) % t = e₀.val ∧ (b.val + d.val) % t = f₀.val
      · rw [ite_eq_left hmod, ite_eq_left hmod]
        let sh : Fin 2 →₀ ℕ :=
          Finsupp.single 0 ((a.val + c.val) / t) + Finsupp.single 1 ((b.val + d.val) / t)
        have hrew : C ((ζC t) ^ (b.val * c.val)) * (X 0 : RatPoly2) ^ ((a.val + c.val) / t) *
            (X 1 : RatPoly2) ^ ((b.val + d.val) / t) * q₁ (a, b) * q₂ (c, d) =
            monomial sh ((ζC t) ^ (b.val * c.val)) * (q₁ (a, b) * q₂ (c, d)) := by
          have hm : (X 0 : RatPoly2) ^ ((a.val + c.val) / t) * (X 1 : RatPoly2) ^ ((b.val + d.val) / t) =
              monomial sh 1 := by
            rw [X_pow_eq_monomial, X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
          rw [mul_assoc (C _), hm, C_mul_monomial, mul_one, mul_assoc]
        rw [hrew]
        -- Expand coefficient of `monomial sh ζ * (q₁ * q₂)` at `m₀`!
        rw [MvPolynomial.coeff_monomial_mul']
        by_cases hle : sh ≤ m₀
        · rw [ite_eq_left hle, MvPolynomial.coeff_mul]
          -- Show every `(k₁, k₂) ∈ antidiagonal (m₀ - sh)` with nonzero product MUST satisfy
          -- `a = a₁, b = b₁, c = c₂, d = d₂` and `k₁ = m₁, k₂ = m₂`!
          let m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 (p₁.1 / t) + Finsupp.single 1 (p₁.2 / t)
          let m₂ : Fin 2 →₀ ℕ := Finsupp.single 0 (p₂.1 / t) + Finsupp.single 1 (p₂.2 / t)
          have hpair_eq : ∀ k₁ k₂ : Fin 2 →₀ ℕ, k₁ + k₂ = m₀ - sh →
              (q₁ (a, b)).coeff k₁ ≠ 0 → (q₂ (c, d)).coeff k₂ ≠ 0 →
              a = a₁ ∧ b = b₁ ∧ c = c₂ ∧ d = d₂ ∧ k₁ = m₁ ∧ k₂ = m₂ := by
            intro k₁ k₂ hsum hk₁ hk₂
            let x₁ : ℕ × ℕ := (t * k₁ 0 + a.val, t * k₁ 1 + b.val)
            let x₂ : ℕ × ℕ := (t * k₂ 0 + c.val, t * k₂ 1 + d.val)
            have hx₁_ne : coeffAt t ht q₁ x₁ ≠ 0 := by
              rw [← mem_suppLex_iff ht q₁ x₁]
              exact mem_biUnion.mpr ⟨(a, b), mem_univ _, mem_image.mpr ⟨k₁, mem_support_iff.mpr hk₁, rfl⟩⟩
            have hx₂_ne : coeffAt t ht q₂ x₂ ≠ 0 := by
              rw [← mem_suppLex_iff ht q₂ x₂]
              exact mem_biUnion.mpr ⟨(c, d), mem_univ _, mem_image.mpr ⟨k₂, mem_support_iff.mpr hk₂, rfl⟩⟩
            have hle₁ : toLex x₁ ≤ toLex p₁ := hmax₁ x₁ hx₁_ne
            have hle₂ : toLex x₂ ≤ toLex p₂ := hmax₂ x₂ hx₂_ne
            -- Compute `x₁.1 + x₂.1 = p₁.1 + p₂.1` and `x₁.2 + x₂.2 = p₁.2 + p₂.2`!
            have hsum' := (congrArg (· + sh) hsum).trans (tsub_add_cancel_of_le hle)
            have h0eq : k₁ 0 + k₂ 0 + (a.val + c.val) / t = pSum.1 / t := by
              simpa [m₀, sh] using DFunLike.congr_fun hsum' 0
            have h1eq : k₁ 1 + k₂ 1 + (b.val + d.val) / t = pSum.2 / t := by
              simpa [m₀, sh] using DFunLike.congr_fun hsum' 1
            have hs1 : x₁.1 + x₂.1 = p₁.1 + p₂.1 := by
              dsimp only [x₁, x₂, pSum, e₀] at h0eq hmod ⊢
              have hda := Nat.div_add_mod (a.val + c.val) t
              have hds := Nat.div_add_mod (p₁.1 + p₂.1) t
              have he0 : (a.val + c.val) % t = (p₁.1 + p₂.1) % t := hmod.1
              nlinarith
            have hs2 : x₁.2 + x₂.2 = p₁.2 + p₂.2 := by
              dsimp only [x₁, x₂, pSum, f₀] at h1eq hmod ⊢
              have hdb := Nat.div_add_mod (b.val + d.val) t
              have hds := Nat.div_add_mod (p₁.2 + p₂.2) t
              have hf0 : (b.val + d.val) % t = (p₁.2 + p₂.2) % t := hmod.2
              nlinarith
            -- From `toLex x₁ ≤ toLex p₁`, `toLex x₂ ≤ toLex p₂`, and `x₁ + x₂ = p₁ + p₂`, deduce `x₁ = p₁` and `x₂ = p₂`!
            have hx₁_fst : x₁.1 ≤ p₁.1 := (Prod.Lex.le_iff.mp hle₁).elim le_of_lt (fun h => h.1.le)
            have hx₂_fst : x₂.1 ≤ p₂.1 := (Prod.Lex.le_iff.mp hle₂).elim le_of_lt (fun h => h.1.le)
            have heq_fst₁ : x₁.1 = p₁.1 := by omega
            have heq_fst₂ : x₂.1 = p₂.1 := by omega
            have hx₁_snd : x₁.2 ≤ p₁.2 := by
              rcases Prod.Lex.le_iff.mp hle₁ with hlt | ⟨_, hsnd⟩
              · exact (hlt.ne heq_fst₁).elim
              · exact hsnd
            have hx₂_snd : x₂.2 ≤ p₂.2 := by
              rcases Prod.Lex.le_iff.mp hle₂ with hlt | ⟨_, hsnd⟩
              · exact (hlt.ne heq_fst₂).elim
              · exact hsnd
            have heq_snd₁ : x₁.2 = p₁.2 := by omega
            have heq_snd₂ : x₂.2 = p₂.2 := by omega
            -- Recover `(a, b, c, d, k₁, k₂)` by div/mod `t`!
            have ha_eq : a = a₁ := Fin.ext (by
              have := congrArg (· % t) heq_fst₁
              simpa [x₁, a₁, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt] using this)
            have hb_eq : b = b₁ := Fin.ext (by
              have := congrArg (· % t) heq_snd₁
              simpa [x₁, b₁, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt] using this)
            have hc_eq : c = c₂ := Fin.ext (by
              have := congrArg (· % t) heq_fst₂
              simpa [x₂, c₂, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt] using this)
            have hd_eq : d = d₂ := Fin.ext (by
              have := congrArg (· % t) heq_snd₂
              simpa [x₂, d₂, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt] using this)
            have hk₁_eq : k₁ = m₁ := by
              ext i; fin_cases i
              · have := congrArg (· / t) heq_fst₁
                simpa [x₁, m₁, Nat.mul_add_div ht, Nat.div_eq_of_lt a.isLt] using this
              · have := congrArg (· / t) heq_snd₁
                simpa [x₁, m₁, Nat.mul_add_div ht, Nat.div_eq_of_lt b.isLt] using this
            have hk₂_eq : k₂ = m₂ := by
              ext i; fin_cases i
              · have := congrArg (· / t) heq_fst₂
                simpa [x₂, m₂, Nat.mul_add_div ht, Nat.div_eq_of_lt c.isLt] using this
              · have := congrArg (· / t) heq_snd₂
                simpa [x₂, m₂, Nat.mul_add_div ht, Nat.div_eq_of_lt d.isLt] using this
            exact ⟨ha_eq, hb_eq, hc_eq, hd_eq, hk₁_eq, hk₂_eq⟩
          by_cases habcd : a = a₁ ∧ b = b₁ ∧ c = c₂ ∧ d = d₂
          · rcases habcd with ⟨rfl, rfl, rfl, rfl⟩
            rw [ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
            have hm_mem : (m₁, m₂) ∈ Finset.antidiagonal (m₀ - sh) := by
              rw [Finset.mem_antidiagonal]
              apply (eq_tsub_iff_add_eq_of_le hle).mpr
              ext i
              fin_cases i <;> simp [m₁, m₂, m₀, sh, pSum, a₁, b₁, c₂, d₂, quotient_carry ht]
            rw [Finset.sum_eq_single (m₁, m₂)]
            · exact (mul_assoc _ _ _).symm
            · rintro ⟨k₁, k₂⟩ hk hne
              by_cases h1 : (q₁ (a₁, b₁)).coeff k₁ = 0
              · simp [h1]
              · by_cases h2 : (q₂ (c₂, d₂)).coeff k₂ = 0
                · simp [h2]
                · obtain ⟨_, _, _, _, rfl, rfl⟩ := hpair_eq k₁ k₂ (Finset.mem_antidiagonal.mp hk) h1 h2
                  exact (hne rfl).elim
            · intro hnm; exact (hnm hm_mem).elim
          · rw [ite_eq_right habcd]
            have hsum0 : (∑ x ∈ Finset.antidiagonal (m₀ - sh),
                (q₁ (a, b)).coeff x.1 * (q₂ (c, d)).coeff x.2) = 0 := by
              refine sum_eq_zero fun ⟨k₁, k₂⟩ hk => ?_
              by_cases h1 : (q₁ (a, b)).coeff k₁ = 0
              · simp [h1]
              · by_cases h2 : (q₂ (c, d)).coeff k₂ = 0
                · simp [h2]
                · obtain ⟨ha, hb, hc, hd, _, _⟩ := hpair_eq k₁ k₂ (Finset.mem_antidiagonal.mp hk) h1 h2
                  exact (habcd ⟨ha, hb, hc, hd⟩).elim
            rw [hsum0, mul_zero]
        · -- `¬ (sh ≤ m₀)`: then `(a, b, c, d)` cannot be `(a₁, b₁, c₂, d₂)`!
          rw [ite_eq_right hle]
          by_cases habcd : a = a₁ ∧ b = b₁ ∧ c = c₂ ∧ d = d₂
          · exfalso
            rcases habcd with ⟨rfl, rfl, rfl, rfl⟩
            apply hle
            intro i
            fin_cases i
            · simpa [sh, m₀, pSum, a₁, c₂] using
                ((Nat.le_add_left _ _).trans_eq (quotient_carry ht p₁.1 p₂.1))
            · simpa [sh, m₀, pSum, b₁, d₂] using
                ((Nat.le_add_left _ _).trans_eq (quotient_carry ht p₁.2 p₂.2))
          · rw [ite_eq_right habcd]
      · rw [ite_eq_right hmod, ite_eq_right hmod, AddMonoidAlgebra.coeff_zero]; rfl
    simp_rw [hterm_val]
    have hmod0 : (a₁.val + c₂.val) % t = e₀.val ∧ (b₁.val + d₂.val) % t = f₀.val := by
      exact ⟨(Nat.add_mod _ _ _).symm, (Nat.add_mod _ _ _).symm⟩
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_eq_single c₂]
        · rw [Finset.sum_eq_single d₂]
          · rw [ite_eq_left hmod0, ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
          · intro d _ hd; simp [hd]
          · intro hm; exact (hm (mem_univ _)).elim
        · intro c _ hc; simp [hc]
        · intro hm; exact (hm (mem_univ _)).elim
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (mem_univ _)).elim
    · intro a _ ha; simp [ha]
    · intro hm; exact (hm (mem_univ _)).elim
  intro hzero
  have hc0 : coeffAt t ht (mulPoly t ht q₁ q₂) pSum = 0 := by
    rw [hzero]; simp [coeffAt]
  rw [hcoeff_prod] at hc0
  have hζne : (ζC t) ^ ((p₁.2 % t) * (p₂.1 % t)) ≠ 0 :=
    pow_ne_zero _ (Complex.exp_ne_zero _)
  exact mul_ne_zero (mul_ne_zero hζne hp₁_ne) hp₂_ne hc0


end SecantCubic.Cyclic
