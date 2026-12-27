import Kreiss.OneCircle

noncomputable section
namespace Kreiss
open Polynomial Metric

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

omit [CompleteSpace B] in
theorem FiniteK.circle_bound {A : B} (h : FiniteK A) {R : ℝ} (hr : 1 < R) :
    (R-1) * circleMax A R ≤ K A := by
  rw [← le_div_iff₀' (sub_pos.mpr hr)]
  apply csSup_le ((NormedSpace.sphere_nonempty.mpr (by linarith : 0 ≤ R)).image _)
  rintro _ ⟨z,hz,rfl⟩
  have he := mem_sphere_zero_iff_norm.mp hz
  rw [le_div_iff₀' (sub_pos.mpr hr)]
  have hh := h.le ⟨z,he.symm ▸ hr⟩
  change (‖z‖ - 1) * ‖resolvent A z‖ ≤ _ at hh
  rwa [he] at hh

theorem FiniteK.norm_one_le {A : B} (h : FiniteK A) : ‖(1:B)‖ ≤ K A := by
  by_contra! hgt
  obtain ⟨R,hR⟩ := exists_gt (max 1 (‖(1:B)‖ / (‖(1:B)‖ - K A)))
  have hr : 1 < R := (le_max_left _ _).trans_lt hR
  have hl := (div_lt_iff₀ (sub_pos.mpr hgt)).mp ((le_max_right _ _).trans_lt hR)
  have he : 1 < ENNReal.ofReal R := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < R)).mpr hr
  have hh := power_circle A 0 (by linarith : 0 < R) (h.radius_le.trans_lt he)
  rw [pow_zero,zero_add,pow_one] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hr.le),
    mul_le_mul_of_nonneg_left (h.circle_bound hr) (by linarith : 0 ≤ R),hl]

omit [CompleteSpace B] in
theorem FiniteK.hs {A : B} (h : FiniteK A) {k : ℕ} (hk : 0 < k) :
    spectralRadius ℂ A < ENNReal.ofReal (outerRadius k) := by
  apply h.radius_le.trans_lt
  simpa using (ENNReal.ofReal_lt_ofReal_iff
    (zero_lt_one.trans (outerRadius_gt hk))).mpr (outerRadius_gt hk)

theorem FiniteK.short {A : B} (h : FiniteK A) (k : ℕ) :
    ‖A^k‖ ≤ Cstar (k+1) * K A := by
  cases k with
  | zero => simpa using h.norm_one_le
  | succ k => exact h.power_le (Nat.succ_pos _)

theorem delta_le {n : ℕ} (hn : 2 ≤ n) : delta n ≤ Cstar n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 1/(16*(n:ℝ)) ≤ n - 1/2 - (n+1/2:ℝ)*0 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h := (le_div_iff₀ (Cstar_pos _)).mp (scalar_arithmetic hn le_rfl hh)
  simpa using h

theorem FiniteK.long {A : B} {n k : ℕ} (h : FiniteK A) (ha : Annihilated A n)
    (hn : 2 ≤ n) (hk : n ≤ k) :
    ‖A^k‖ ≤ (Cstar n - delta n) * K A :=
  (long_circle ha hn hk (h.hs (by omega))).trans
    (mul_le_mul_of_nonneg_left (h.kappa_le (by omega)) (sub_nonneg.mpr (delta_le hn)))

omit [CompleteSpace B] in
theorem linear_annihilator {A : B} (ha : Annihilated A 1) : ∃ c : ℂ, A = c • (1:B) := by
  rcases subsingleton_or_nontrivial B with h|h
  · exact ⟨0,Subsingleton.elim _ _⟩
  obtain ⟨p,hp,hd,he⟩ := ha
  have hh := eq_X_add_C_of_natDegree_le_one hd
  rw [hh,map_add,map_mul,aeval_C,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] at he
  have h1 : p.coeff 1 ≠ 0 := by
    intro hz
    rw [hz,zero_smul,zero_add,smul_eq_zero] at he
    have hc := he.resolve_right one_ne_zero
    exact hp (by rw [hh,hz,hc,map_zero,zero_mul,zero_add])
  refine ⟨(p.coeff 1)⁻¹ * (-p.coeff 0),?_⟩
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left he,inv_smul_smul₀ h1]

theorem FiniteK.dim_one {A : B} (h : FiniteK A) (ha : Annihilated A 1) (k : ℕ) :
    ‖A^k‖ ≤ K A := by
  rcases subsingleton_or_nontrivial B with hb|hb
  · rw [Subsingleton.elim (A^k) 0,norm_zero]
    exact K_nonneg h
  obtain ⟨c,hc⟩ := linear_annihilator ha
  have he : ‖c‖ ≤ 1 := by
    by_contra! hgt
    have hu : IsUnit (algebraMap ℂ B c - A) := h.regular ⟨c,hgt⟩
    rw [Algebra.algebraMap_eq_smul_one,← hc,sub_self] at hu
    exact hu.ne_zero rfl
  nth_rw 1 [hc]
  rw [smul_pow,one_pow,norm_smul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) he)).trans h.norm_one_le

theorem pointwise_bound {A : B} {n : ℕ} (hn : 1 ≤ n) (ha : Annihilated A n)
    (h : FiniteK A) (k : ℕ) : ‖A^k‖ ≤ Cstar n * K A := by
  rcases hn.eq_or_lt with rfl|hn'
  · simpa using h.dim_one ha k
  rcases lt_or_ge k n with hk|hk
  · exact (h.short k).trans (mul_le_mul_of_nonneg_right
      (Cstar_strict.monotoneOn (Nat.succ_pos _) hn hk) (K_nonneg h))
  · exact (h.long ha hn' hk).trans (mul_le_mul_of_nonneg_right
      (sub_le_self _ (delta_pos hn').le) (K_nonneg h))

theorem theorem_1a_algebra {A : B} {n : ℕ} (hn : 1 ≤ n) (ha : Annihilated A n)
    (h : FiniteK A) : (⨆ k : ℕ, ‖A^k‖) ≤ Cstar n * K A :=
  ciSup_le (pointwise_bound hn ha h)

theorem theorem_1a {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} (hn : 1 ≤ n) (dim : Module.finrank ℂ E = n) (A : E →L[ℂ] E) (h : FiniteK A) :
    (⨆ k : ℕ, ‖A^k‖) ≤ Cstar n * K A := by
  let := FiniteDimensional.completeSpace ℂ E
  exact theorem_1a_algebra hn (dim ▸ finite_annihilated A) h
end Kreiss
