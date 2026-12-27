import Kreiss.Smooth
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem strict_circle [Nontrivial E] (smooth : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (fun y : E => ‖y‖) x)
    (A : E →L[ℂ] E) {k : ℕ} (hk : 0 < k) {R : ℝ} (hr : 0 < R)
    (hs : spectralRadius ℂ A < ENNReal.ofReal R) :
    ‖A^k‖ < R^(k+1) * circleMax A R := by
  let := FiniteDimensional.completeSpace ℂ E
  let B := (R:ℂ)⁻¹ • A
  let M := R * circleMax A R
  have hm : 0 < M := mul_pos hr (circleMax_pos hr hs)
  have he : ‖B^k‖ = ‖A^k‖ / R^k := by
    unfold B
    rw [smul_pow,norm_smul,norm_pow,norm_inv,Complex.norm_of_nonneg hr.le,inv_pow,div_eq_inv_mul]
  suffices hh : ‖B^k‖ < M by
    rw [he,div_lt_iff₀ (by positivity)] at hh
    exact hh.trans_eq (by unfold M;rw [pow_succ];ring)
  by_contra! hge
  have heq : ‖B^k‖ = M := by
    apply le_antisymm _ hge
    rw [he,div_le_iff₀ (by positivity)]
    exact (power_circle A k hr hs).trans_eq (by unfold M;rw [pow_succ];ring)
  obtain ⟨x,hx,hx'⟩ := norm_attained (B^k)
  obtain ⟨φ,hφ,hφ'⟩ := exists_dual_vector'' ℂ ((B^k) x)
  change φ ((B^k) x) = (‖(B^k) x‖:ℂ) at hφ'
  rw [hx',heq] at hφ'
  let l := φ.comp (ContinuousLinearMap.apply ℂ E x)
  obtain ⟨P,Q,_,_,hq,hgen⟩ := rational_gen (finite_annihilated A) l hr hs
  let F := fun w : ℂ => w⁻¹^k • (φ.comp (gen B w))
  have hb (w : ℂ) (hw : ‖w‖ = 1) (y : E) : ‖F w y‖ ≤ M * ‖y‖ := by
    change ‖w⁻¹^k • φ (gen B w y)‖ ≤ _
    rw [norm_smul,norm_pow,norm_inv,hw,inv_one,one_pow,one_mul]
    exact (φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans
      (((gen B w).le_opNorm _).trans (mul_le_mul_of_nonneg_right (gen_bound hr hs hw) (norm_nonneg _))))
  have hxw (w : ℂ) (hw : ‖w‖ = 1) : F w x = mode k (rat P Q) w := by
    rw [mode,hgen w hw.le]
    rfl
  have hc := mode_cont k (hq.rat_cont P)
  have hav : Avg (fun w => (mode k (rat P Q) w).re) = M := by
    rw [avg_re (hc.circleIntegrable zero_le_one)]
    change (coeff (rat P Q) k).re = _
    rw [coeff_gen hq _ l hgen]
    change (φ ((B^k) x)).re = _
    rw [hφ',ofReal_re]
  have hfx (w : ℂ) (hw : ‖w‖ = 1) : (F w x).re = M := by
    rw [hxw w hw]
    apply avg_extreme (continuous_re.comp_continuousOn hc) _ hav hw
    intro z hz
    rw [Function.comp_apply,← hxw z hz]
    exact (re_le_norm _).trans ((hb z hz x).trans_eq (by rw [hx,mul_one]))
  have hplus : ‖(1:ℂ)‖ = 1 := norm_one
  have hminus : ‖(-1:ℂ)‖ = 1 := by simp
  have hext := support_unique hx (smooth x (norm_ne_zero_iff.mp (by rw [hx]; norm_num)))
    _ _ (hb _ hplus) (hb _ hminus) (hfx _ hplus) (hfx _ hminus)
  have hinv (w : ℂ) (hw : ‖w‖ = 1) (y : E) :
      F w ((1-w • B) y) = w⁻¹^k * φ y := by
    have hu : IsUnit (1 - w • B) := by
      unfold B
      rw [smul_smul]
      apply isUnit_one_sub_smul_of_lt_inv_spectralRadius
      rwa [← ofReal_norm,norm_mul,hw,norm_inv,Complex.norm_of_nonneg hr.le,one_mul,
        ENNReal.ofReal_inv_of_pos hr,ENNReal.inv_lt_inv]
    change w⁻¹^k * φ ((gen B w * (1-w • B)) y) = _
    rw [gen,Ring.inverse_mul_cancel _ hu]
    rfl
  have hp (y : E) : φ y = F 1 y - F 1 (B y) := by
    have hh := hinv _ hplus y
    rw [one_smul,inv_one,one_pow,one_mul] at hh
    exact hh.symm.trans (map_sub (F 1) y (B y))
  have hm' (y : E) : (-1:ℂ)^k * φ y = F 1 y + F 1 (B y) := by
    have hh := hinv _ hminus y
    rw [neg_one_smul,sub_neg_eq_add,inv_neg,inv_one,← hext] at hh
    exact hh.symm.trans (map_add (F 1) y (B y))
  have hh := support_contradiction hk hp hm' x
  rw [hφ'] at hh
  exact hm.ne' (by exact_mod_cast hh)

theorem theorem_1d {n : ℕ} (hn : 2 ≤ n) (dim : Module.finrank ℂ E = n)
    (smooth : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (fun y : E => ‖y‖) x)
    (A : E →L[ℂ] E) (h : FiniteK A) :
    (⨆ k : ℕ, ‖A^k‖) < Cstar n * K A := by
  let := FiniteDimensional.completeSpace ℂ E
  let : Nontrivial E := Module.finrank_pos_iff.mp (by rw [dim]; omega)
  have hk : 0 < K A := (norm_pos_iff.mpr one_ne_zero).trans_le h.norm_one_le
  have hm : 0 < n-1 := by omega
  have hmid : ‖A^(n-1)‖ < Cstar n * K A := by
    have he := strict_circle smooth A hm (zero_lt_one.trans (outerRadius_gt hm)) (h.hs hm)
    have hh (j : ℕ) (hj : 0 < j) : outerRadius j ^ (j+1) * circleMax A (outerRadius j) =
        Cstar (j+1)*kappa A j := by
      have hp : (0:ℝ) < j := by positivity
      rw [kappa, Cstar_succ, outerRadius, div_pow, pow_succ (j:ℝ)]
      field_simp
    rw [hh _ hm,Nat.sub_add_cancel (by omega)] at he
    exact he.trans_le (mul_le_mul_of_nonneg_left (h.kappa_le hm) (Cstar_pos _).le)
  let c := max (‖A^(n-1)‖) (max (Cstar (n-1) * K A) ((Cstar n - delta n)*K A))
  have hc : c < Cstar n * K A := max_lt hmid (max_lt
    (mul_lt_mul_of_pos_right (Cstar_strict (show 1 ≤ n-1 by omega) (show 1 ≤ n by omega)
      (by omega)) hk)
    (mul_lt_mul_of_pos_right (sub_lt_self _ (delta_pos hn)) hk))
  apply lt_of_le_of_lt (ciSup_le ?_) hc
  intro k
  rcases lt_trichotomy k (n-1) with hl|rfl|hl
  · exact (h.short k).trans ((mul_le_mul_of_nonneg_right
      (Cstar_strict.monotoneOn (Nat.succ_pos k) hm hl) hk.le).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  · exact le_max_left _ _
  · exact (h.long (dim ▸ finite_annihilated A) hn (by omega : n ≤ k)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

theorem theorem_1d_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {n : ℕ} (hn : 2 ≤ n) (dim : Module.finrank ℂ H = n)
    (A : H →L[ℂ] H) (h : FiniteK A) :
    (⨆ k : ℕ, ‖A^k‖) < Cstar n * K A :=
  by
    let := InnerProductSpace.rclikeToReal ℂ H
    exact theorem_1d hn dim (fun _ hx => differentiableAt_id.norm ℝ hx) A h
end Kreiss
