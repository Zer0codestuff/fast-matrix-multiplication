import SecantCubic.HigherSpaces

/-!
# A basis of powers in one affine chart

Normalization at a common coordinate leaves enough independent powers
for every middle catalecticant, including rectangular ones.
-/

noncomputable section

namespace SecantCubic

open Finset MvPolynomial

def affinePowers (m : ℕ) {d : ℕ} (a : Fin d) : Set (VeroneseTensor m d) :=
  {y | ∃ v : Fin d → ℂ, v a = 1 ∧ y = veronesePure v}

theorem span_affine_powers (m : ℕ) {d : ℕ} (a : Fin d) :
    Submodule.span ℂ (affinePowers m a) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨φ, hφne, hφ0⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  let c : MonotoneTuple d m → ℂ := fun i => φ (Pi.single i 1)
  let Q : MvPolynomial (Fin d) ℂ := ∑ i : MonotoneTuple d m, C (c i) * ∏ j, X (i.val j)
  have heval (v : Fin d → ℂ) : eval v Q = φ (veronesePure v) := by
    have hexp : veronesePure (k := m) v =
        ∑ i : MonotoneTuple d m, veronesePure v i • Pi.single i (1 : ℂ) := by
      ext i
      simp [Pi.single_apply]
    rw [hexp, map_sum]
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X, map_smul, smul_eq_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hQ : Q = 0 := by
    refine MvPolynomial.funext_set (fun _ => ({0} : Set ℂ)ᶜ)
      (fun _ => (Set.finite_singleton _).infinite_compl) ?_
    intro v hv
    have h : v a ≠ 0 := hv a (Set.mem_univ _)
    have mem : veronesePure (k := m) ((v a)⁻¹ • v) ∈ Submodule.span ℂ (affinePowers m a) :=
      Submodule.subset_span ⟨_, inv_mul_cancel₀ h, rfl⟩
    have e : veronesePure (k := m) v =
        (v a ^ m) • veronesePure (k := m) ((v a)⁻¹ • v) := by
      funext i
      simp only [veronesePure, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const,
        card_univ, Fintype.card_fin, inv_pow]
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h), one_mul]
    rw [heval, e, map_zero]
    exact hφ0 (Submodule.smul_mem _ _ mem)
  have htop : (⊤ : Submodule ℂ (VeroneseTensor m d)) ≤ LinearMap.ker φ := by
    rw [← span_veronesePure_eq_top]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← heval, hQ, map_zero]
  exact hφne (LinearMap.ker_eq_top.mp (top_unique htop))

theorem affine_power_basis (m : ℕ) {d : ℕ} (a : Fin d) :
    ∃ v : MonotoneTuple d m → Fin d → ℂ, (∀ i, v i a = 1) ∧
      LinearIndependent ℂ (fun i => veronesePure (k := m) (v i)) := by
  classical
  obtain ⟨s, hs, he, hi⟩ := exists_linearIndependent ℂ (affinePowers m a)
  rw [span_affine_powers] at he
  let _ : Finite s := hi.finite
  let _ : Fintype s := Fintype.ofFinite _
  have hc := finrank_span_eq_card hi
  rw [Subtype.range_coe, he, finrank_top, Module.finrank_pi] at hc
  let e : MonotoneTuple d m ≃ s := Fintype.equivOfCardEq hc
  choose v hv hval using fun x : s => hs x.property
  refine ⟨fun i => v (e i), fun i => hv (e i), ?_⟩
  have hf : (fun i => veronesePure (k := m) (v (e i))) =
      (fun x : s => (x : VeroneseTensor m d)) ∘ e := funext fun i => (hval (e i)).symm
  rw [hf]
  exact hi.comp e e.injective

end SecantCubic
