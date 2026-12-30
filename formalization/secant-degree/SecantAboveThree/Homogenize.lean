import SecantAboveThree.NoetherNorm

/-!
# Homogenization, Dehomogenization, and Span Degree Reduction (Eq. 2 Algebra)

Unconditional proof of the Section 1 / S Section 5.2 degree-cost reduction:
if `f^k` lies in the span of products of at most `k * n` homogeneous generators of degree `<= h`
in `M_var` variables (so `N = M_var + 1`), then `f` itself lies in the span of products of at most
`n + (h - 1) * N` generators and single variables.
Specializing to `M_var = 3 * w^2`, `N = 3 * w^2 + 1`, `h = 3 * Q`, `n = 2 * D`
yields the exact cost `2 * D + (3 * Q - 1) * (3 * w^2 + 1)` of Equation (2).
-/

noncomputable section
namespace SecantAboveThree
open Finset MvPolynomial
open scoped Classical

/-- The `ℂ`-linear span of products of at most `r` elements from a set `G` of polynomials. -/
def ProdSpan {σ : Type*} (G : Set (MvPolynomial σ ℂ)) (r : ℕ) :
    Submodule ℂ (MvPolynomial σ ℂ) :=
  Submodule.span ℂ {p | ∃ L : List (MvPolynomial σ ℂ), L.length ≤ r ∧ (∀ g ∈ L, g ∈ G) ∧ p = L.prod}

theorem prodSpan_mono {σ : Type*} {G₁ G₂ : Set (MvPolynomial σ ℂ)} {r₁ r₂ : ℕ}
    (hG : G₁ ⊆ G₂) (hr : r₁ ≤ r₂) : ProdSpan G₁ r₁ ≤ ProdSpan G₂ r₂ := by
  apply Submodule.span_mono
  rintro p ⟨L, hlen, hmem, rfl⟩
  exact ⟨L, hlen.trans hr, fun g hg => hG (hmem g hg), rfl⟩

theorem mem_prodSpan_of_list {σ : Type*} {G : Set (MvPolynomial σ ℂ)} {r : ℕ}
    (L : List (MvPolynomial σ ℂ)) (hlen : L.length ≤ r) (hmem : ∀ g ∈ L, g ∈ G) :
    L.prod ∈ ProdSpan G r :=
  Submodule.subset_span ⟨L, hlen, hmem, rfl⟩

theorem one_mem_prodSpan {σ : Type*} (G : Set (MvPolynomial σ ℂ)) (r : ℕ) :
    (1 : MvPolynomial σ ℂ) ∈ ProdSpan G r :=
  mem_prodSpan_of_list [] (Nat.zero_le r) (by simp)

theorem prodSpan_mul {σ : Type*} {G : Set (MvPolynomial σ ℂ)} {r₁ r₂ : ℕ}
    {p₁ p₂ : MvPolynomial σ ℂ} (h₁ : p₁ ∈ ProdSpan G r₁) (h₂ : p₂ ∈ ProdSpan G r₂) :
    p₁ * p₂ ∈ ProdSpan G (r₁ + r₂) := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by rw [add_mul]; exact Submodule.add_mem _ hx hy)
    (fun a _ _ hx => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx) h₁
  rintro _ ⟨L₁, hl₁, hm₁, rfl⟩
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by rw [mul_add]; exact Submodule.add_mem _ hx hy)
    (fun a _ _ hx => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx) h₂
  rintro _ ⟨L₂, hl₂, hm₂, rfl⟩
  rw [← List.prod_append]
  refine mem_prodSpan_of_list (L₁ ++ L₂) (by simp; omega) fun g hg => ?_
  rcases List.mem_append.mp hg with h | h
  · exact hm₁ g h
  · exact hm₂ g h

theorem prodSpan_prod {σ ι : Type*} {G : Set (MvPolynomial σ ℂ)}
    (s : Finset ι) (r : ι → ℕ) (f : ι → MvPolynomial σ ℂ)
    (hf : ∀ i ∈ s, f i ∈ ProdSpan G (r i)) :
    ∏ i ∈ s, f i ∈ ProdSpan G (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simp [one_mem_prodSpan]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact prodSpan_mul (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem monomial_mem_prodSpan_vars {σ : Type*} (α : σ →₀ ℕ) (c : ℂ) :
    monomial α c ∈ ProdSpan (Set.range (X : σ → MvPolynomial σ ℂ)) α.degree := by
  rw [← mul_one c, ← C_mul_monomial, ← smul_eq_C_mul]
  apply Submodule.smul_mem
  have hprod : monomial α (1 : ℂ) = ∏ i ∈ α.support, (X i : MvPolynomial σ ℂ) ^ α i := by
    rw [monomial_eq, map_one, one_mul]
    rfl
  rw [hprod]
  have hpow : ∀ i : σ, ∀ e : ℕ, (X i : MvPolynomial σ ℂ) ^ e ∈
      ProdSpan (Set.range (X : σ → MvPolynomial σ ℂ)) e := by
    intro i e
    induction e with
    | zero => simpa using one_mem_prodSpan _ 0
    | succ e ih =>
      rw [pow_succ]
      have hX1 : (X i : MvPolynomial σ ℂ) ∈ ProdSpan (Set.range (X : σ → MvPolynomial σ ℂ)) 1 := by
        simpa using mem_prodSpan_of_list (G := Set.range (X : σ → MvPolynomial σ ℂ)) (r := 1)
          [X i] (by simp) (by simp)
      exact prodSpan_mul ih hX1
  have hmem := prodSpan_prod α.support α (fun i => X i ^ α i) (fun i _ => hpow i (α i))
  rw [Finsupp.degree_apply]
  exact hmem

theorem homogeneous_mem_prodSpan_vars {σ : Type*} {f : MvPolynomial σ ℂ} {s : ℕ}
    (hf : f.IsHomogeneous s) :
    f ∈ ProdSpan (Set.range (X : σ → MvPolynomial σ ℂ)) s := by
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  have hdeg : α.degree = s := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hα)
  rw [← hdeg]
  exact monomial_mem_prodSpan_vars α (f.coeff α)

/-- Degree bound from power membership: if `f != 0` is homogeneous of degree `s` and `f^k`
lies in `ProdSpan (range G) (k * n)` where every generator has degree `<= h`, then `s <= h * n`. -/
theorem degree_le_of_pow_mem_prodSpan {σ : Type*} {M h n k s : ℕ}
    (hk : 1 ≤ k) {G : Fin M → MvPolynomial σ ℂ} {d : Fin M → ℕ}
    (hG : ∀ i : Fin M, (G i).IsHomogeneous (d i)) (hd : ∀ i : Fin M, d i ≤ h)
    {f : MvPolynomial σ ℂ} (hfne : f ≠ 0) (hfhom : f.IsHomogeneous s)
    (hpow : f ^ k ∈ ProdSpan (Set.range G) (k * n)) :
    s ≤ h * n := by
  have hfk_ne : f ^ k ≠ 0 := pow_ne_zero k hfne
  have hfk_hom : (f ^ k).IsHomogeneous (k * s) := by simpa [mul_comm] using hfhom.pow k
  have htot : ∀ p ∈ ProdSpan (Set.range G) (k * n), p.totalDegree ≤ h * (k * n) := by
    intro p hp
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => (totalDegree_add x y).trans (max_le hx hy))
      (fun a x _ hx => (totalDegree_smul_le a x).trans hx) hp
    rintro _ ⟨L, hlen, hmem, rfl⟩
    have hLdeg : ∀ L' : List (MvPolynomial σ ℂ), (∀ g ∈ L', g ∈ Set.range G) →
        L'.prod.totalDegree ≤ h * L'.length := by
      intro L'
      induction L' with
      | nil => intro _; simp
      | cons g L'' ih =>
        intro hL'
        simp only [List.prod_cons, List.length_cons]
        obtain ⟨i, rfl⟩ := hL' g (by simp)
        have hg_deg : (G i).totalDegree ≤ h := (hG i).totalDegree_le.trans (hd i)
        have htail := ih (fun x hx => hL' x (by simp [hx]))
        calc
          (G i * L''.prod).totalDegree ≤ (G i).totalDegree + L''.prod.totalDegree := totalDegree_mul _ _
          _ ≤ h + h * L''.length := Nat.add_le_add hg_deg htail
          _ = h * (L''.length + 1) := by ring
    exact (hLdeg L hmem).trans (Nat.mul_le_mul_left h hlen)
  have hdeg_eq : (f ^ k).totalDegree = k * s := hfk_hom.totalDegree hfk_ne
  have hle : k * s ≤ h * (k * n) := hdeg_eq ▸ htot (f ^ k) hpow
  have hle' : k * s ≤ k * (h * n) := by linarith
  exact Nat.le_of_mul_le_mul_left hle' (by omega)

/-- Homogenized generator list in `MvPolynomial (Option σ) ℂ` (`none` is the homogenizing variable `z`):
index `0` is `z^h`, and index `i + 1` is `z^(h - d i) * rename some (G i)`. -/
def homGen {σ : Type*} {M : ℕ} (h : ℕ) (G : Fin M → MvPolynomial σ ℂ) (d : Fin M → ℕ) :
    Fin (M + 1) → MvPolynomial (Option σ) ℂ :=
  Fin.cases (X none ^ h) (fun i => X none ^ (h - d i) * rename some (G i))

theorem homGen_isHomogeneous {σ : Type*} {M : ℕ} (h : ℕ)
    (G : Fin M → MvPolynomial σ ℂ) (d : Fin M → ℕ)
    (hG : ∀ i : Fin M, (G i).IsHomogeneous (d i)) (hd : ∀ i : Fin M, d i ≤ h)
    (j : Fin (M + 1)) :
    (homGen h G d j).IsHomogeneous h := by
  refine Fin.cases ?_ ?_ j
  · simp only [homGen, Fin.cases_zero]
    simpa using (isHomogeneous_X ℂ (none : Option σ)).pow h
  · intro i
    simp only [homGen, Fin.cases_succ]
    have h1 : (X (none : Option σ) ^ (h - d i) : MvPolynomial (Option σ) ℂ).IsHomogeneous (h - d i) := by
      simpa using (isHomogeneous_X ℂ (none : Option σ)).pow (h - d i)
    have h2 : (rename some (G i)).IsHomogeneous (d i) := IsHomogeneous.rename_isHomogeneous (hG i)
    have hmul := h1.mul h2
    rwa [Nat.sub_add_cancel (hd i)] at hmul

/-- Homogenization lemma: if `f^k in ProdSpan (range G) (k * n)` with `f` homogeneous of degree `s`,
then `y = z^(h*n - s) * rename some f` is homogeneous of degree `h*n` and `y^k` lies in
`Algebra.adjoin ℂ (range (homGen h G d))`, so `y` is integral over that subalgebra. -/
theorem homogenize_power_integral {σ : Type*} {M h n k s : ℕ}
    (hk : 1 ≤ k) {G : Fin M → MvPolynomial σ ℂ} {d : Fin M → ℕ}
    (hG : ∀ i : Fin M, (G i).IsHomogeneous (d i)) (hd : ∀ i : Fin M, d i ≤ h)
    {f : MvPolynomial σ ℂ} (hfhom : f.IsHomogeneous s) (hsn : s ≤ h * n)
    (hpow : f ^ k ∈ ProdSpan (Set.range G) (k * n)) :
    let y : MvPolynomial (Option σ) ℂ := X none ^ (h * n - s) * rename some f
    y.IsHomogeneous (h * n) ∧ IsIntegral (Algebra.adjoin ℂ (Set.range (homGen h G d))) y := by
  intro y
  have hy_hom : y.IsHomogeneous (h * n) := by
    have h1 : (X (none : Option σ) ^ (h * n - s) : MvPolynomial (Option σ) ℂ).IsHomogeneous (h * n - s) := by
      simpa using (isHomogeneous_X ℂ (none : Option σ)).pow (h * n - s)
    have h2 : (rename some f).IsHomogeneous s := IsHomogeneous.rename_isHomogeneous hfhom
    simpa [Nat.sub_add_cancel hsn] using h1.mul h2
  -- Show y^k ∈ Algebra.adjoin ℂ (Set.range (homGen h G d)).
  let A := Algebra.adjoin ℂ (Set.range (homGen h G d))
  have hyk_mem : y ^ k ∈ A := by
    -- Express f^k = homogeneousComponent (k * s) (f^k), and prove for any p in ProdSpan:
    -- X none ^ (h * k * n - k * s) * rename some (homogeneousComponent (k * s) p) ∈ A.
    have hkey : ∀ p ∈ ProdSpan (Set.range G) (k * n),
        X none ^ (h * (k * n) - k * s) * rename some (homogeneousComponent (k * s) p) ∈ A := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨L, hlen, hmem, rfl⟩
        -- Each element of L is G i_l of degree d i_l; compute the list's total degree.
        have hlist : ∀ L' : List (MvPolynomial σ ℂ), (∀ g ∈ L', g ∈ Set.range G) →
            ∃ D : ℕ, L'.prod.IsHomogeneous D ∧ D ≤ h * L'.length ∧
              X none ^ (h * L'.length - D) * rename some L'.prod ∈ A := by
          intro L' hL'
          induction L' with
          | nil =>
            refine ⟨0, isHomogeneous_one σ ℂ, by simp, ?_⟩
            simp
          | cons g L'' ih =>
            obtain ⟨i, rfl⟩ := hL' g (by simp)
            obtain ⟨D, hDhom, hDle, hDmem⟩ := ih (fun x hx => hL' x (by simp [hx]))
            refine ⟨d i + D, (hG i).mul hDhom, ?_, ?_⟩
            · simp only [List.length_cons]
              have := hd i
              have : h * (L''.length + 1) = h + h * L''.length := by ring
              omega
            · simp only [List.prod_cons, List.length_cons, map_mul]
              have hgi_mem : homGen h G d i.succ ∈ A := Algebra.subset_adjoin ⟨i.succ, rfl⟩
              have hexp : h * (L''.length + 1) - (d i + D) = (h - d i) + (h * L''.length - D) := by
                have := hd i
                have : h * (L''.length + 1) = h + h * L''.length := by ring
                omega
              rw [hexp, pow_add]
              have hrearr :
                  (X (none : Option σ) ^ (h - d i) * X none ^ (h * L''.length - D)) *
                    (rename some (G i) * rename some L''.prod) =
                  (X none ^ (h - d i) * rename some (G i)) *
                    (X none ^ (h * L''.length - D) * rename some L''.prod) := by ring
              rw [hrearr]
              exact A.mul_mem hgi_mem hDmem
        obtain ⟨D, hDhom, hDle, hDmem⟩ := hlist L hmem
        rw [homogeneousComponent_of_mem hDhom]
        split_ifs with heq
        · subst heq
          have hzh_mem : (X (none : Option σ) ^ h : MvPolynomial (Option σ) ℂ) ∈ A :=
            Algebra.subset_adjoin ⟨0, rfl⟩
          have hpad : (X (none : Option σ) ^ h : MvPolynomial (Option σ) ℂ) ^ (k * n - L.length) ∈ A :=
            A.pow_mem hzh_mem _
          have hexp : h * (k * n) - k * s = h * (k * n - L.length) + (h * L.length - k * s) := by
            have h1 : h * L.length ≤ h * (k * n) := Nat.mul_le_mul_left h hlen
            have h2 : h * (k * n - L.length) + h * L.length = h * (k * n) := by
              rw [← mul_add, Nat.sub_add_cancel hlen]
            omega
          rw [hexp, pow_add, pow_mul, mul_assoc]
          exact A.mul_mem hpad hDmem
        · simp
      · simp
      · intro x₁ x₂ _ _ h₁ h₂
        rw [map_add, map_add, mul_add]
        exact A.add_mem h₁ h₂
      · intro a x _ hx
        rw [map_smul, map_smul, mul_smul_comm]
        exact A.smul_mem hx a
    have hfk_hom : (f ^ k).IsHomogeneous (k * s) := by simpa [mul_comm] using hfhom.pow k
    have hres := hkey (f ^ k) hpow
    rw [homogeneousComponent_eq_self hfk_hom, map_pow] at hres
    have hyk_eq : y ^ k = X none ^ (h * (k * n) - k * s) * (rename some f) ^ k := by
      unfold y
      rw [mul_pow, ← pow_mul]
      congr 2
      have : k * (h * n - s) = k * (h * n) - k * s := Nat.mul_sub k (h * n) s
      rw [mul_comm (h * n - s) k, this]
      congr 1
      ring
    rwa [hyk_eq]
  -- Since y^k ∈ A and k >= 1, y is a root of the monic polynomial X^k - C ⟨y^k, hyk_mem⟩ over A.
  refine ⟨hy_hom, ?_⟩
  let P : Polynomial A := Polynomial.X ^ k - Polynomial.C ⟨y ^ k, hyk_mem⟩
  have hPmon : P.Monic := by
    apply Polynomial.monic_X_pow_sub_C
    omega
  have hProot : Polynomial.eval₂ (Subalgebra.val A) y P = 0 := by
    simp [P, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  exact ⟨P, hPmon, hProot⟩

/-- Dehomogenization algebra homomorphism `z |-> 1`, `X v |-> X v`. -/
def dehom {σ : Type*} : MvPolynomial (Option σ) ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval (fun o => Option.elim o 1 X)

theorem dehom_rename_some {σ : Type*} (f : MvPolynomial σ ℂ) :
    dehom (rename some f) = f := by
  unfold dehom
  rw [aeval_rename]
  exact congrArg (fun φ => φ f) aeval_X_left

theorem dehom_X_none {σ : Type*} : dehom (X (none : Option σ)) = 1 := by
  simp [dehom]

theorem dehom_homGen {σ : Type*} {M : ℕ} (h : ℕ) (G : Fin M → MvPolynomial σ ℂ)
    (d : Fin M → ℕ) (j : Fin (M + 1)) :
    dehom (homGen h G d j) ∈ ProdSpan (Set.range G ∪ Set.range (X : σ → MvPolynomial σ ℂ)) 1 := by
  refine Fin.cases ?_ ?_ j
  · simp only [homGen, Fin.cases_zero, map_pow, dehom_X_none, one_pow]
    exact one_mem_prodSpan _ 1
  · intro i
    simp only [homGen, Fin.cases_succ, map_mul, map_pow, dehom_X_none, one_pow, one_mul,
      dehom_rename_some]
    simpa using mem_prodSpan_of_list
      (G := Set.range G ∪ Set.range (X : σ → MvPolynomial σ ℂ)) (r := 1) [G i]
      (by simp) (by simp)

theorem dehom_monomial_mem_prodSpan {σ : Type*} (β : Option σ →₀ ℕ) :
    dehom (monomial β (1 : ℂ)) ∈
      ProdSpan (Set.range (X : σ → MvPolynomial σ ℂ)) β.degree := by
  have hprod : monomial β (1 : ℂ) = ∏ o ∈ β.support, (X o : MvPolynomial (Option σ) ℂ) ^ β o := by
    rw [monomial_eq, map_one, one_mul]
    rfl
  rw [hprod, map_prod]
  have hfac : ∀ o ∈ β.support,
      dehom ((X o : MvPolynomial (Option σ) ℂ) ^ β o) ∈
        ProdSpan (Set.range (X : σ → MvPolynomial σ ℂ)) (β o) := by
    intro o _
    rw [map_pow]
    cases o with
    | none =>
      rw [dehom_X_none, one_pow]
      exact one_mem_prodSpan _ _
    | some v =>
      have hv : dehom (X (some v)) = X v := by simp [dehom]
      rw [hv]
      induction (β (some v)) with
      | zero => simpa using one_mem_prodSpan _ 0
      | succ e ih =>
        rw [pow_succ]
        have hX1 : (X v : MvPolynomial σ ℂ) ∈ ProdSpan (Set.range (X : σ → MvPolynomial σ ℂ)) 1 := by
          simpa using mem_prodSpan_of_list (G := Set.range (X : σ → MvPolynomial σ ℂ)) (r := 1)
            [X v] (by simp) (by simp)
        exact prodSpan_mul ih hX1
  rw [Finsupp.degree_apply]
  exact prodSpan_prod β.support β _ hfac

/-- Unconditional Section 1 / S Section 5.2 span-degree reduction theorem:
over `ℂ`, for homogeneous generators `G_1, ..., G_M` of degrees `<= h` (`h >= 1`) in
`Fintype.card σ` variables (so `N = Fintype.card σ + 1`), if `f` is homogeneous and
`f^k in ProdSpan (range G) (k * n)` for some `k >= 1`, then
`f in ProdSpan (range G ∪ range X) (n + (h - 1) * N)`. -/
theorem span_degree_reduction {σ : Type*} [Fintype σ] {M h n k s : ℕ}
    (hh : 1 ≤ h) (hk : 1 ≤ k)
    {G : Fin M → MvPolynomial σ ℂ} {d : Fin M → ℕ}
    (hG : ∀ i : Fin M, (G i).IsHomogeneous (d i)) (hd : ∀ i : Fin M, d i ≤ h)
    {f : MvPolynomial σ ℂ} (hfhom : f.IsHomogeneous s)
    (hpow : f ^ k ∈ ProdSpan (Set.range G) (k * n)) :
    f ∈ ProdSpan (Set.range G ∪ Set.range (X : σ → MvPolynomial σ ℂ))
      (n + (h - 1) * (Fintype.card σ + 1)) := by
  let N := Fintype.card σ + 1
  by_cases hf0 : f = 0
  · subst hf0; exact Submodule.zero_mem _
  have hsn : s ≤ h * n := degree_le_of_pow_mem_prodSpan hk hG hd hf0 hfhom hpow
  -- Case 1: n <= N. Use individual variables directly since s <= h * n <= n + (h - 1) * N.
  by_cases hleN : n ≤ N
  · have hs_bound : s ≤ n + (h - 1) * N := by
      have h1 : h * n = n + (h - 1) * n := by
        cases h with
        | zero => omega
        | succ h' => simp [Nat.succ_mul, add_comm]
      have h2 : (h - 1) * n ≤ (h - 1) * N := Nat.mul_le_mul_left (h - 1) hleN
      omega
    exact prodSpan_mono Set.subset_union_right hs_bound (homogeneous_mem_prodSpan_vars hfhom)
  -- Case 2: N < n. Homogenize, apply Noether normalization, Frobenius ideal-power theorem, and dehomogenize.
  have hNlt : N < n := by omega
  obtain ⟨hy_hom, hy_int⟩ := homogenize_power_integral hk hG hd hfhom hsn hpow
  let y : MvPolynomial (Option σ) ℂ := X none ^ (h * n - s) * rename some f
  -- Transport Option σ to Fin N to apply homogeneous_noether_normalization.
  let e : Option σ ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N])
  let renE : MvPolynomial (Option σ) ℂ ≃ₐ[ℂ] MvPolynomial (Fin N) ℂ := renameEquiv ℂ e
  let gN : Fin (M + 1) → MvPolynomial (Fin N) ℂ := fun j => renE (homGen h G d j)
  have hgN_hom : ∀ j, (gN j).IsHomogeneous h :=
    fun j => IsHomogeneous.rename_isHomogeneous (homGen_isHomogeneous h G d hG hd j)
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  obtain ⟨r, uN, hrN, huN_span, huN_hom, hgN_int⟩ :=
    homogeneous_noether_normalization (by omega : 0 < h) gN hgN_hom
  -- Transport uN back to Option σ.
  let u : Fin r → MvPolynomial (Option σ) ℂ := fun j => renE.symm (uN j)
  have hu_hom : ∀ j : Fin r, (u j).IsHomogeneous h :=
    fun j => IsHomogeneous.rename_isHomogeneous (huN_hom j)
  have hu_span : ∀ j : Fin r, u j ∈ Submodule.span ℂ (Set.range (homGen h G d)) := by
    intro j
    have hmem := huN_span j
    have hmap := Submodule.apply_mem_span_image_of_mem_span renE.symm.toLinearMap hmem
    rw [← Set.range_comp] at hmap
    have hcomp : (renE.symm.toLinearMap ∘ gN) = homGen h G d := by
      funext i
      exact renE.symm_apply_apply _
    rwa [hcomp] at hmap
  -- Transfer integrality: homGen is integral over Algebra.adjoin ℂ (range u), hence y is integral over it.
  have hhomGen_int : ∀ i : Fin (M + 1), IsIntegral (Algebra.adjoin ℂ (Set.range u)) (homGen h G d i) := by
    intro i
    obtain ⟨P, hPmon, hProot⟩ := hgN_int i
    -- Pull back P along renE.symm restricted to the subalgebras.
    have hrange : ∀ a : Algebra.adjoin ℂ (Set.range uN), renE.symm a.val ∈ Algebra.adjoin ℂ (Set.range u) := by
      intro a
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ a.property
      · rintro _ ⟨j, rfl⟩; exact Algebra.subset_adjoin ⟨j, rfl⟩
      · intro c; rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ c
      · intro x y _ _ hx hy; rw [map_add]; exact Subalgebra.add_mem _ hx hy
      · intro x y _ _ hx hy; rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
    let φ : Algebra.adjoin ℂ (Set.range uN) →+* Algebra.adjoin ℂ (Set.range u) :=
      { toFun := fun a => ⟨renE.symm a.val, hrange a⟩
        map_one' := Subtype.ext (map_one renE.symm)
        map_mul' := fun a b => Subtype.ext (map_mul renE.symm a.val b.val)
        map_zero' := Subtype.ext (map_zero renE.symm)
        map_add' := fun a b => Subtype.ext (map_add renE.symm a.val b.val) }
    refine ⟨P.map φ, hPmon.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomm : (algebraMap (Algebra.adjoin ℂ (Set.range u)) (MvPolynomial (Option σ) ℂ)).comp φ =
        renE.symm.toRingHom.comp
          (algebraMap (Algebra.adjoin ℂ (Set.range uN)) (MvPolynomial (Fin N) ℂ)) := rfl
    rw [hcomm]
    have hroot' := congrArg renE.symm hProot
    rw [map_zero] at hroot'
    have hev : renE.symm (Polynomial.eval₂
          (algebraMap (Algebra.adjoin ℂ (Set.range uN)) (MvPolynomial (Fin N) ℂ)) (gN i) P) =
        Polynomial.eval₂ (renE.symm.toRingHom.comp
          (algebraMap (Algebra.adjoin ℂ (Set.range uN)) (MvPolynomial (Fin N) ℂ)))
          (renE.symm (gN i)) P :=
      Polynomial.hom_eval₂ P _ renE.symm.toRingHom (gN i)
    rw [hev, renE.symm_apply_apply] at hroot'
    exact hroot'
  -- Transitivity of integrality: y is integral over Algebra.adjoin ℂ (range u).
  have hy_int_u : IsIntegral (Algebra.adjoin ℂ (Set.range u)) y := by
    let A := Algebra.adjoin ℂ (Set.range u)
    let B := Algebra.adjoin ℂ (Set.range (homGen h G d))
    have hB_int : ∀ b : B, IsIntegral A b.val := by
      intro b
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ b.property
      · rintro _ ⟨j, rfl⟩; exact hhomGen_int j
      · intro a; exact isIntegral_algebraMap (x := algebraMap ℂ A a)
      · intro x y _ _ hx hy; exact hx.add hy
      · intro x y _ _ hx hy; exact hx.mul hy
    exact isIntegral_trans_subalgebra A B hB_int hy_int
  -- Extract homogeneous integral relation and apply characteristic-zero Frobenius ideal-power theorem.
  obtain ⟨m, c, hmpos, hc, hrel⟩ := homogeneous_integral_relation (by omega : 0 < h) hu_hom hy_hom hy_int_u
  have hrn : r < n := lt_of_le_of_lt hrN hNlt
  have hy_ideal : y ∈ (Ideal.span (Set.range u)) ^ (n - r) :=
    ideal_power_of_integral_rel_complex hrn hmpos hu_hom hy_hom hc hrel
  have hy_span : y ∈ Submodule.span ℂ (Set.range (homPowBasis u h n)) :=
    (homogeneous_mem_ideal_pow_iff_span hrn.le hu_hom hy_hom).mp hy_ideal
  -- Dehomogenize!
  have hdehom_y : dehom y = f := by
    simp [y, map_mul, map_pow, dehom_X_none, dehom_rename_some]
  let Gtot : Set (MvPolynomial σ ℂ) := Set.range G ∪ Set.range (X : σ → MvPolynomial σ ℂ)
  have hdehom_u : ∀ j : Fin r, dehom (u j) ∈ ProdSpan Gtot 1 := by
    intro j
    have hu_j := hu_span j
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun a _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hu_j
    rintro _ ⟨i, rfl⟩
    exact dehom_homGen h G d i
  have hdehom_span : ∀ z ∈ Submodule.span ℂ (Set.range (homPowBasis u h n)),
      dehom z ∈ ProdSpan Gtot (n + (h - 1) * N) := by
    intro z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun a _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hz
    rintro _ ⟨⟨β, α⟩, rfl⟩
    unfold homPowBasis
    rw [map_mul, map_prod]
    have hβ : dehom (monomial β.val (1 : ℂ)) ∈ ProdSpan Gtot (h * r) := by
      have h1 := dehom_monomial_mem_prodSpan β.val
      rw [β.property] at h1
      exact prodSpan_mono Set.subset_union_right le_rfl h1
    have hα : (∏ j : Fin r, dehom (u j ^ α.val j)) ∈ ProdSpan Gtot (n - r) := by
      have hpow : ∀ j : Fin r, dehom (u j ^ α.val j) ∈ ProdSpan Gtot (α.val j) := by
        intro j
        rw [map_pow]
        induction (α.val j) with
        | zero => simpa using one_mem_prodSpan Gtot 0
        | succ e ih =>
          rw [pow_succ]
          exact prodSpan_mul ih (hdehom_u j)
      have hprod := prodSpan_prod univ α.val (fun j => dehom (u j ^ α.val j)) (fun j _ => hpow j)
      rwa [α.property] at hprod
    have hmul := prodSpan_mul hβ hα
    have hcost : h * r + (n - r) ≤ n + (h - 1) * N := by
      have h1 : h * r = r + (h - 1) * r := by
        cases h with
        | zero => omega
        | succ h' => simp [Nat.succ_mul, add_comm]
      have h2 : (h - 1) * r ≤ (h - 1) * N := Nat.mul_le_mul_left (h - 1) hrN
      omega
    exact prodSpan_mono Set.Subset.rfl hcost hmul
  rw [← hdehom_y]
  exact hdehom_span y hy_span

/-- Exact Eq. (2) specialization: for `3 * w^2` variables (`w = Q^2 + 2*Q*U`), generators of
degree `<= 3 * Q` (`Q >= 1`), and `f^k in ProdSpan (range G) (2 * k * D)`, we obtain
`f in ProdSpan (range G ∪ range X) (2 * D + (3 * Q - 1) * (3 * w^2 + 1))`. -/
theorem pfaffian_span_cost_reduction {σ : Type*} [Fintype σ] {M Q U D k s : ℕ}
    (hQ : 1 ≤ Q) (hk : 1 ≤ k)
    (hcard : Fintype.card σ = 3 * (Q ^ 2 + 2 * Q * U) ^ 2)
    {G : Fin M → MvPolynomial σ ℂ} {d : Fin M → ℕ}
    (hG : ∀ i : Fin M, (G i).IsHomogeneous (d i)) (hd : ∀ i : Fin M, d i ≤ 3 * Q)
    {f : MvPolynomial σ ℂ} (hfhom : f.IsHomogeneous s)
    (hpow : f ^ k ∈ ProdSpan (Set.range G) (2 * k * D)) :
    f ∈ ProdSpan (Set.range G ∪ Set.range (X : σ → MvPolynomial σ ℂ))
      (2 * D + (3 * Q - 1) * (3 * (Q ^ 2 + 2 * Q * U) ^ 2 + 1)) := by
  have hpow' : f ^ k ∈ ProdSpan (Set.range G) (k * (2 * D)) := by
    convert hpow using 2
    ring
  have hres := span_degree_reduction (h := 3 * Q) (n := 2 * D) (by omega) hk hG hd hfhom hpow'
  rwa [hcard] at hres

end SecantAboveThree
