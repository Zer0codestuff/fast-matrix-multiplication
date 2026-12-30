import SecantCubic.HigherSpaces

noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial Filter
open scoped Kronecker

private theorem sum_zero_transport {X : Type} {i j : Fintype X} {f g : X → ℂ}
    (h : ∀ x, f x = g x) (h0 : ∑ x ∈ @Finset.univ X i, g x = 0) :
    ∑ x ∈ @Finset.univ X j, f x = 0 := by
  rwa [Subsingleton.elim j i, funext h]
/-- Singleton bound for order-`k` Veronese: `alpha_r >= r + 1` (`VeroneseNoEquation k d r p`
for all `p <= r`). -/
theorem veronese_elementary (k d r p : ℕ) (hp : p ≤ r) : VeroneseNoEquation k d r p := by
  classical
  intro P ⟨hPhom, hPvan⟩
  -- Polarize `P` to a symmetric `p`-linear function on `VeroneseTensor k d`
  -- Since `P` is homogeneous of degree `p`, build symmetric multilinear map via monomials
  have hpol : ∃ F : (Fin p → VeroneseTensor k d) → ℂ,
      (∀ (σ : Equiv.Perm (Fin p)) x, F (x ∘ σ) = F x) ∧
      (∀ (t : Fin p) (x : Fin p → VeroneseTensor k d) (y₁ y₂ : VeroneseTensor k d),
        F (Function.update x t (y₁ + y₂)) = F (Function.update x t y₁) + F (Function.update x t y₂)) ∧
      (∀ (t : Fin p) (x : Fin p → VeroneseTensor k d) (c : ℂ) (y : VeroneseTensor k d),
        F (Function.update x t (c • y)) = c * F (Function.update x t y)) ∧
      (∀ x : VeroneseTensor k d, F (fun _ => x) = eval x P) := by
    -- Build via `∑ m ∈ P.support, c_m * (1/p!) ∑ σ, ∏ t, x (σ t) (e_m t)`
    have one : ∀ m : ↥P.support,
        ∃ F : (Fin p → VeroneseTensor k d) → ℂ,
          (∀ (σ : Equiv.Perm (Fin p)) x, F (x ∘ σ) = F x) ∧
          (∀ t x y₁ y₂, F (Function.update x t (y₁ + y₂)) = F (Function.update x t y₁) + F (Function.update x t y₂)) ∧
          (∀ t x c y, F (Function.update x t (c • y)) = c * F (Function.update x t y)) ∧
          (∀ x, F (fun _ => x) = eval x (monomial m.val (P.coeff m.val))) := by
      intro m
      have hdeg : ∑ idx : MonotoneTuple d k, m.val idx = p := by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        exact hPhom (mem_support_iff.mp m.property)
      let e := Fintype.equivOfCardEq (show Fintype.card (Fin p) =
        Fintype.card (Σ idx : MonotoneTuple d k, Fin (m.val idx)) by simp [Fintype.card_sigma, hdeg])
      let idxOf (t : Fin p) : MonotoneTuple d k := (e t).1
      let c₀ := P.coeff m.val
      let F : (Fin p → VeroneseTensor k d) → ℂ := fun x =>
        (c₀ / (Fintype.card (Equiv.Perm (Fin p)) : ℂ)) *
        ∑ σ : Equiv.Perm (Fin p), ∏ t : Fin p, x (σ t) (idxOf t)
      have hcard : (Fintype.card (Equiv.Perm (Fin p)) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      refine ⟨F, ?_, ?_, ?_, ?_⟩
      · intro π x
        unfold F; congr 1
        refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
        rfl
      · intro t₀ x y₁ y₂
        unfold F
        rw [← mul_add, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun σ _ => ?_
        let s := σ⁻¹ t₀
        have hs : σ s = t₀ := by simp [s]
        have hmul (y : VeroneseTensor k d) :
            ∏ t : Fin p, Function.update x t₀ y (σ t) (idxOf t) =
            y (idxOf s) * ∏ t ∈ univ.erase s, x (σ t) (idxOf t) := by
          rw [← mul_prod_erase univ _ (mem_univ s), hs, Function.update_self]
          congr 1
          refine prod_congr rfl fun t ht => ?_
          have hne : σ t ≠ t₀ := fun heq => (mem_erase.mp ht).1 (σ.injective (heq.trans hs.symm))
          rw [Function.update_of_ne hne]
        rw [hmul, hmul, hmul]; simp only [Pi.add_apply]; ring
      · intro t₀ x c y
        unfold F
        rw [mul_left_comm c, Finset.mul_sum _ _ c]
        congr 1
        refine sum_congr rfl fun σ _ => ?_
        let s := σ⁻¹ t₀
        have hs : σ s = t₀ := by simp [s]
        have hmul (z : VeroneseTensor k d) :
            ∏ t : Fin p, Function.update x t₀ z (σ t) (idxOf t) =
            z (idxOf s) * ∏ t ∈ univ.erase s, x (σ t) (idxOf t) := by
          rw [← mul_prod_erase univ _ (mem_univ s), hs, Function.update_self]
          congr 1
          refine prod_congr rfl fun t ht => ?_
          have hne : σ t ≠ t₀ := fun heq => (mem_erase.mp ht).1 (σ.injective (heq.trans hs.symm))
          rw [Function.update_of_ne hne]
        rw [hmul, hmul]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      · intro x
        unfold F
        simp only [sum_const, card_univ, nsmul_eq_mul]
        rw [← mul_assoc, div_mul_cancel₀ _ hcard, eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
        congr 1
        have he := Equiv.prod_comp e (fun b : Σ idx : MonotoneTuple d k, Fin (m.val idx) => x b.1)
        rw [Fintype.prod_sigma] at he
        simpa [idxOf] using he
    choose F hsym hadd hsmul hdiag using one
    refine ⟨fun x => ∑ m : ↥P.support, F m x,
      fun σ x => sum_congr rfl fun m _ => hsym m σ x,
      fun t x y₁ y₂ => by rw [← sum_add_distrib]; exact sum_congr rfl fun m _ => hadd m t x y₁ y₂,
      fun t x c y => by rw [Finset.mul_sum]; exact sum_congr rfl fun m _ => hsmul m t x c y,
      fun x => ?_⟩
    conv_rhs => rw [P.as_sum, ← sum_attach, map_sum]
    exact sum_congr rfl fun m _ => hdiag m x
  obtain ⟨F, hsym, hadd, hsmul, hdiag⟩ := hpol
  -- `F` vanishes on every `p`-tuple of pure vectors `v : Fin p -> Fin d -> ℂ`
  have hF_pure : ∀ v : Fin p → Fin d → ℂ, F (fun t => veronesePure (v t)) = 0 := by
    intro v
    -- Define `h(s : Fin p -> Fin p) = F (fun t => veronesePure (v (s t)))` and apply `symmetric_test`!
    let h : (Fin p → Fin p) → ℂ := fun s => F (fun t => veronesePure (v (s t)))
    have hh : h = 0 := by
      refine SecantDegree.symmetric_test h (fun s σ => hsym σ (fun t => veronesePure (v (s t)))) ?_
      intro z
      -- Expand `F (fun _ => ∑ i : Fin p, z i • veronesePure (v i))` by multilinearity!
      let G : MultilinearMap (RingHom.id ℂ) (fun _ : Fin p => VeroneseTensor k d) ℂ :=
        MultilinearMap.mk' F (fun m i => hadd i m) (fun m i => hsmul i m)
      have h0 : F (fun _ => ∑ i : Fin p, z i • veronesePure (v i)) = 0 := by
        rw [hdiag]
        -- Pad `z` and `v` from `Fin p` to `Fin r` using `hp : p <= r`!
        let z' : Fin r → ℂ := fun i => if hi : i.val < p then z ⟨i.val, hi⟩ else 0
        let v' : Fin r → Fin d → ℂ := fun i => if hi : i.val < p then v ⟨i.val, hi⟩ else 0
        have heq : (∑ i : Fin p, z i • veronesePure (v i)) = veroneseSecantSum (k := k) r z' v' := by
          ext idx
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, veroneseSecantSum]
          symm
          rw [← sum_subset (s₁ := univ.filter fun i : Fin r => i.val < p) (subset_univ _)]
          · refine Finset.sum_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩)
              (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin p => x.val) h))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hp⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩)
              (fun i hi => by simp [z', v', (mem_filter.mp hi).2])
          · intro i _ hi
            have hge : ¬ i.val < p := by simpa using hi
            simp [z', hge]
        rw [heq]
        exact hPvan z' v'
      change G (fun _ => ∑ i : Fin p, z i • veronesePure (v i)) = 0 at h0
      rw [G.map_sum (α := fun _ => Fin p) (fun _ i => z i • veronesePure (v i))] at h0
      refine sum_zero_transport ?_ h0
      intro s
      rw [G.map_smul_univ (fun t => z (s t)) (fun t => veronesePure (v (s t)))]
      exact mul_comm _ _
    exact congrFun hh id
  -- By multilinearity and `span_veronesePure_eq_top`, `F` vanishes on ALL `p`-tuples!
  have hF_all : ∀ x : Fin p → VeroneseTensor k d, F x = 0 := by
    have hstep : ∀ (U : Finset (Fin p)) (x : Fin p → VeroneseTensor k d),
        (∀ t ∉ U, ∃ v : Fin d → ℂ, x t = veronesePure v) → F x = 0 := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro x hx
        choose v hv using fun t => hx t (notMem_empty t)
        rw [show x = fun t => veronesePure (v t) from funext hv]
        exact hF_pure v
      | @insert a U haU ih =>
        intro x hx
        have hmem : x a ∈ Submodule.span ℂ (Set.range (veronesePure (k := k) (d := d))) := by
          rw [span_veronesePure_eq_top]; trivial
        have harg : F (Function.update x a (x a)) = 0 :=
          Submodule.span_induction (motive := fun y _ => F (Function.update x a y) = 0)
          (by
            rintro _ ⟨v0, rfl⟩
            apply ih (Function.update x a (veronesePure v0))
            intro t ht
            by_cases hta : t = a
            · subst hta; exact ⟨v0, by simp⟩
            · simp only [Function.update_of_ne hta]
              exact hx t (by simp [hta, ht]))
          (by simpa using hsmul a x 0 0)
          (fun y₁ y₂ _ _ hy₁ hy₂ => by rw [hadd, hy₁, hy₂, add_zero])
          (fun c y _ hy => by rw [hsmul, hy, mul_zero])
          hmem
        simpa using harg
    intro x
    exact hstep univ x (fun t ht => (ht (mem_univ t)).elim)
  apply MvPolynomial.funext
  intro x
  rw [← hdiag x, hF_all, map_zero]

end SecantCubic
