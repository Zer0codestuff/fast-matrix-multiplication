import SecantCubic.CyclicProduct


noncomputable section

namespace SecantCubic.Cyclic

open Finset Matrix MvPolynomial
open scoped Kronecker Classical

/-- The cyclic division algebra `CyclicDiv t ht` as a `t^2`-dimensional `RatField2`-vector space
embedded in `Matrix (Fin t) (Fin t) RatField2` via `powLift t ht`. -/
def cyclicEmbed (t : ℕ) (ht : 1 ≤ t) (c : Fin t × Fin t → RatField2) :
    Matrix (Fin t) (Fin t) RatField2 :=
  ∑ p : Fin t × Fin t, powLift t ht (c p) • Bmat t p.1 p.2

theorem cyclicEmbed_injective {t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (cyclicEmbed t ht) := by
  intro c₁ c₂ h
  have h0 : ∑ p : Fin t × Fin t, (powLift t ht (c₁ p) - powLift t ht (c₂ p)) • Bmat t p.1 p.2 = 0 := by
    simp only [sub_smul, sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have hall := Fintype.linearIndependent_iff.mp (Bmat_linearIndependent ht) _ h0
  funext p
  exact powLift_injective ht (sub_eq_zero.mp (hall p))

private theorem clear_denominators {t : ℕ} (ht : 1 ≤ t)
    (c : Fin t × Fin t → RatField2) :
    ∃ (d : RatPoly2) (q : Fin t × Fin t → RatPoly2), d ≠ 0 ∧
        ι₂ (powSubst t d) • cyclicEmbed t ht c = evalPoly t q := by
  have hone : ∀ p, ∃ (n d : RatPoly2), d ≠ 0 ∧ ι₂ d * c p = ι₂ n := fun p => by
    obtain ⟨⟨n, d, hd⟩, heq⟩ := IsLocalization.surj (nonZeroDivisors RatPoly2) (c p)
    exact ⟨n, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, by simpa [ι₂, mul_comm] using heq⟩
  choose n d hd hnd using hone
  let D : RatPoly2 := ∏ p : Fin t × Fin t, d p
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hd p
  let q : Fin t × Fin t → RatPoly2 := fun p => (∏ r ∈ univ.erase p, d r) * n p
  have heq : ι₂ (powSubst t D) • cyclicEmbed t ht c = evalPoly t q := by
    unfold cyclicEmbed evalPoly
    rw [Finset.smul_sum]
    refine sum_congr rfl fun p _ => ?_
    have hsplit : D = (∏ r ∈ univ.erase p, d r) * d p := by
      rw [mul_comm]; exact (Finset.mul_prod_erase univ d (mem_univ p)).symm
    have hn : ι₂ D * c p = ι₂ (q p) := by
      rw [hsplit, map_mul, mul_assoc, hnd p, ← map_mul]
    rw [smul_smul, ← powLift_apply_num ht D, ← map_mul, hn, powLift_apply_num ht]
  exact ⟨D, q, hD, heq⟩

theorem cyclicEmbed_mem_mul {t : ℕ} (ht : 1 ≤ t) (c₁ c₂ : Fin t × Fin t → RatField2) :
    ∃ c₃ : Fin t × Fin t → RatField2,
      cyclicEmbed t ht c₁ * cyclicEmbed t ht c₂ = cyclicEmbed t ht c₃ := by
  obtain ⟨d₁, q₁, hd₁, he₁⟩ := clear_denominators ht c₁
  obtain ⟨d₂, q₂, hd₂, he₂⟩ := clear_denominators ht c₂
  let d12 : RatField2 := ι₂ (d₁ * d₂)
  have hd12 : d12 ≠ 0 := by
    unfold d12; rw [← map_zero ι₂]; exact fun h => mul_ne_zero hd₁ hd₂ (ι₂_injective h)
  refine ⟨fun p => d12⁻¹ * ι₂ (mulPoly t ht q₁ q₂ p), ?_⟩
  have hLne : ι₂ (powSubst t (d₁ * d₂)) ≠ 0 := by
    rw [← map_zero ι₂]
    exact fun h => mul_ne_zero hd₁ hd₂ (powSubst_injective ht (by rw [map_zero]; exact ι₂_injective h))
  apply smul_right_injective (Matrix (Fin t) (Fin t) RatField2) hLne
  have hlhs : ι₂ (powSubst t (d₁ * d₂)) • (cyclicEmbed t ht c₁ * cyclicEmbed t ht c₂) =
      evalPoly t (mulPoly t ht q₁ q₂) := by
    rw [map_mul, map_mul, ← evalPoly_mul ht q₁ q₂, ← he₁, ← he₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  change ι₂ (powSubst t (d₁ * d₂)) • (cyclicEmbed t ht c₁ * cyclicEmbed t ht c₂) =
      ι₂ (powSubst t (d₁ * d₂)) • cyclicEmbed t ht _
  rw [hlhs]
  unfold cyclicEmbed evalPoly
  rw [Finset.smul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [smul_smul, ← powLift_apply_num ht (d₁ * d₂), ← map_mul, ← mul_assoc]
  have hcancel : ι₂ (d₁ * d₂) * d12⁻¹ = 1 := mul_inv_cancel₀ hd12
  rw [hcancel, one_mul, powLift_apply_num ht]

theorem cyclicEmbed_noZeroDiv {t : ℕ} (ht : 1 ≤ t) {c₁ c₂ : Fin t × Fin t → RatField2}
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) : cyclicEmbed t ht c₁ * cyclicEmbed t ht c₂ ≠ 0 := by
  have hfrac : ∀ (c : Fin t × Fin t → RatField2), c ≠ 0 →
      ∃ (d : RatPoly2) (q : Fin t × Fin t → RatPoly2), d ≠ 0 ∧ q ≠ 0 ∧
        ι₂ (powSubst t d) • cyclicEmbed t ht c = evalPoly t q := by
    intro c hc
    obtain ⟨D, q, hD, heq⟩ := clear_denominators ht c
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, (evalPoly_eq_zero_iff ht 0).mpr rfl] at heq
      have hDne : ι₂ (powSubst t D) ≠ 0 := by
        rw [← map_zero ι₂]
        exact fun h => hD (powSubst_injective ht (by rw [map_zero]; exact ι₂_injective h))
      have hc0 := smul_eq_zero.mp heq |>.resolve_left hDne
      have hcz : cyclicEmbed t ht 0 = 0 := by simp [cyclicEmbed]
      exact hc (cyclicEmbed_injective ht (hc0.trans hcz.symm))
    exact ⟨D, q, hD, hq_ne, heq⟩
  obtain ⟨d₁, q₁, _, hq₁, he₁⟩ := hfrac c₁ h₁
  obtain ⟨d₂, q₂, _, hq₂, he₂⟩ := hfrac c₂ h₂
  intro h0
  have hprod : evalPoly t (mulPoly t ht q₁ q₂) = 0 := by
    rw [← evalPoly_mul ht q₁ q₂, ← he₁, ← he₂, Matrix.smul_mul, Matrix.mul_smul, h0, smul_zero, smul_zero]
  exact mulPoly_ne_zero ht hq₁ hq₂ ((evalPoly_eq_zero_iff ht _).mp hprod)

/-- Subring of `Matrix (Fin t) (Fin t) RatField2` forming the cyclic division algebra. -/
def cyclicSubring (t : ℕ) (ht : 1 ≤ t) : Subring (Matrix (Fin t) (Fin t) RatField2) :=
  { carrier := { M | ∃ c, M = cyclicEmbed t ht c }
    mul_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact cyclicEmbed_mem_mul ht c₁ c₂
    one_mem' := ⟨Pi.single (⟨0, ht⟩, ⟨0, ht⟩) 1, by
      unfold cyclicEmbed
      rw [Finset.sum_eq_single (⟨0, ht⟩, ⟨0, ht⟩)]
      · simp [Bmat_zero_zero ht]
      · intro p _ hp; simp [Pi.single_eq_of_ne hp]
      · intro hm; exact (hm (mem_univ _)).elim⟩
    add_mem' := by
      rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      refine ⟨c₁ + c₂, ?_⟩
      unfold cyclicEmbed; simp only [Pi.add_apply, map_add, add_smul, sum_add_distrib]
    zero_mem' := ⟨0, by simp [cyclicEmbed]⟩
    neg_mem' := by
      rintro _ ⟨c, rfl⟩
      refine ⟨-c, ?_⟩
      unfold cyclicEmbed; simp only [Pi.neg_apply, map_neg, neg_smul, sum_neg_distrib] }

/-- Carrier type of the cyclic division algebra of degree `t`. -/
abbrev CyclicDiv (t : ℕ) (ht : 1 ≤ t) := ↥(cyclicSubring t ht)

abbrev cyclicDivRing (t : ℕ) (ht : 1 ≤ t) : DivisionRing (CyclicDiv t ht) := by
  have hmul_inv : ∀ x : CyclicDiv t ht, x.1 ≠ 0 →
      ∃ y : CyclicDiv t ht, x.1 * y.1 = 1 ∧ y.1 * x.1 = 1 := by
    intro x hx
    obtain ⟨cx, hcx⟩ := x.2
    have hcx_ne : cx ≠ 0 := fun h0 => hx (by rw [hcx, h0]; simp [cyclicEmbed])
    let Lfun (c : Fin t × Fin t → RatField2) : Fin t × Fin t → RatField2 :=
      Classical.choose (cyclicEmbed_mem_mul ht cx c)
    have hLfun : ∀ c, cyclicEmbed t ht (Lfun c) = x.1 * cyclicEmbed t ht c := fun c => by
      rw [hcx]; exact (Classical.choose_spec (cyclicEmbed_mem_mul ht cx c)).symm
    let L : (Fin t × Fin t → RatField2) →ₗ[RatField2] (Fin t × Fin t → RatField2) :=
      { toFun := Lfun
        map_add' := fun c₁ c₂ => cyclicEmbed_injective ht (by
          rw [hLfun]
          have hadd : ∀ a b, cyclicEmbed t ht (a + b) = cyclicEmbed t ht a + cyclicEmbed t ht b := fun a b => by
            unfold cyclicEmbed; simp only [Pi.add_apply, map_add, add_smul, sum_add_distrib]
          rw [hadd, hadd, Matrix.mul_add, hLfun, hLfun])
        map_smul' := fun r c => cyclicEmbed_injective ht (by
          rw [hLfun]
          have hsmul : ∀ (a : RatField2) b, cyclicEmbed t ht (a • b) = powLift t ht a • cyclicEmbed t ht b := fun a b => by
            unfold cyclicEmbed; rw [Finset.smul_sum]
            refine sum_congr rfl fun p _ => by rw [Pi.smul_apply, smul_eq_mul, map_mul, smul_smul]
          rw [hsmul, RingHom.id_apply, hsmul, Matrix.mul_smul, hLfun]) }
    have hLinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      by_contra hc_ne
      have h0 : cyclicEmbed t ht cx * cyclicEmbed t ht c = 0 := by
        rw [← hcx, ← hLfun, show Lfun c = 0 from hc]; simp [cyclicEmbed]
      exact cyclicEmbed_noZeroDiv ht hcx_ne hc_ne h0
    have hLsurj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective (f := L)).mp hLinj
    obtain ⟨c1, hc1⟩ := (cyclicSubring t ht).one_mem'
    obtain ⟨cy, hcy⟩ := hLsurj c1
    have hxy : x.1 * cyclicEmbed t ht cy = 1 := by
      rw [← hLfun cy, show Lfun cy = c1 from hcy, ← hc1]
    exact ⟨⟨cyclicEmbed t ht cy, cy, rfl⟩, hxy, mul_eq_one_comm.mp hxy⟩
  exact
    { toRing := (cyclicSubring t ht).toRing
      inv := fun x => if hx : x.1 = 0 then 0 else Classical.choose (hmul_inv x hx)
      exists_pair_ne := ⟨0, 1, fun h => by
        have h01 : (0 : Matrix (Fin t) (Fin t) RatField2) = 1 := congrArg Subtype.val h
        have := congrArg (fun M : Matrix (Fin t) (Fin t) RatField2 => M ⟨0, ht⟩ ⟨0, ht⟩) h01
        simp at this⟩
      mul_inv_cancel := fun x hx => by
        have hx1 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
        apply Subtype.ext
        change x.1 * (if h : x.1 = 0 then (0 : CyclicDiv t ht) else Classical.choose (hmul_inv x h)).1 = 1
        rw [dite_eq_right hx1]
        exact (Classical.choose_spec (hmul_inv x hx1)).1
      inv_zero := by
        apply Subtype.ext
        change (if h : (0 : Matrix (Fin t) (Fin t) RatField2) = 0 then (0 : CyclicDiv t ht) else _).1 = 0
        rw [dite_eq_left rfl]
        rfl
      nnqsmul := _
      qsmul := _ }


end SecantCubic.Cyclic
