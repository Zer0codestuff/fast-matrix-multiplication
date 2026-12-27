import Kreiss.Attainment
import Kreiss.Strictness

/-! Equality `‖A^(n-1)‖ = C*(n) K(A)` forces `K(A) ≥ crit (n-1)`, for every norm. -/

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- On the extremal circle the scalar function is a monomial, hence also inside it. -/
theorem rigid_circle [Nontrivial E] (A : E →L[ℂ] E) {k : ℕ} {R : ℝ} (hr : 0 < R)
    (hs : spectralRadius ℂ A < ENNReal.ofReal R) (heq : ‖A^k‖ = R^(k+1) * circleMax A R) :
    ∃ x : E, ∃ φ : E →L[ℂ] ℂ, ‖x‖ = 1 ∧ ‖φ‖ ≤ 1 ∧
      ∀ z : ℂ, R ≤ ‖z‖ → φ (resolvent A z x) = (‖A^k‖:ℂ) * z⁻¹^(k+1) := by
  let := FiniteDimensional.completeSpace ℂ E
  let B := (R:ℂ)⁻¹ • A
  let M := R * circleMax A R
  have hm : 0 < M := mul_pos hr (circleMax_pos hr hs)
  have hR0 : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hB : ‖B^k‖ = M := by
    unfold B
    rw [smul_pow,norm_smul,norm_pow,norm_inv,Complex.norm_of_nonneg hr.le,heq,inv_pow]
    unfold M
    rw [pow_succ]
    field_simp
  obtain ⟨x,hx,hx'⟩ := norm_attained (B^k)
  obtain ⟨φ,hφ,hφ'⟩ := exists_dual_vector'' ℂ ((B^k) x)
  change φ ((B^k) x) = (‖(B^k) x‖:ℂ) at hφ'
  rw [hx',hB] at hφ'
  let l := φ.comp (ContinuousLinearMap.apply ℂ E x)
  obtain ⟨P,Q,_,_,hq,hgen⟩ := rational_gen (finite_annihilated A) l hr hs
  have hb (w : ℂ) (hw : ‖w‖ = 1) : ‖rat P Q w‖ ≤ M := by
    rw [hgen w hw.le]
    change ‖φ (gen B w x)‖ ≤ _
    refine (φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans ?_)
    exact ((gen B w).le_opNorm _).trans (by rw [hx,mul_one]; exact gen_bound hr hs hw)
  have hc := mode_cont k (hq.rat_cont P)
  have hav : Avg (fun w => (mode k (rat P Q) w).re) = M := by
    rw [avg_re (hc.circleIntegrable zero_le_one)]
    change (coeff (rat P Q) k).re = _
    rw [coeff_gen hq _ l hgen]
    change (φ ((B^k) x)).re = _
    rw [hφ',ofReal_re]
  have hcirc (w : ℂ) (hw : ‖w‖ = 1) : rat P Q w = M * w^k := by
    have hre : (mode k (rat P Q) w).re = M :=
      avg_extreme (continuous_re.comp_continuousOn hc)
        (fun z hz => (re_le_norm _).trans ((norm_mode k _ hz).le.trans (hb z hz))) hav hw
    have hn : ‖mode k (rat P Q) w‖ ≤ M := (norm_mode k _ hw).le.trans (hb w hw)
    have him : (mode k (rat P Q) w).im = 0 := by
      have h1 := Complex.sq_norm (mode k (rat P Q) w)
      rw [normSq_apply, hre] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [mul_self_nonneg (mode k (rat P Q) w).im]
    have he : mode k (rat P Q) w = M := Complex.ext hre (by rw [him, ofReal_im])
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
    rw [← he, mode, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hw0, one_pow, one_mul]
  let S := P - C (M:ℂ) * X^k * Q
  have hS (w : ℂ) (hw : ‖w‖ ≤ 1) : rat S Q w = rat P Q w - M * w^k := by
    simp only [rat, S, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    rw [sub_div, mul_div_cancel_right₀ _ (hq w hw)]
  have hin (w : ℂ) (hw : ‖w‖ ≤ 1) : rat P Q w = M * w^k := by
    have hh := rat_max (P := S) hq (M := 0)
      (fun z hz => by rw [hS z hz.le, hcirc z hz, sub_self, norm_zero]) hw
    rw [hS w hw] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  refine ⟨x,φ,hx,hφ,fun z hz => ?_⟩
  have hzp := hr.trans_le hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzp
  have hw : ‖(R:ℂ)*z⁻¹‖ ≤ 1 := by
    rw [norm_mul,norm_inv,Complex.norm_of_nonneg hr.le,← div_eq_mul_inv,div_le_one hzp]
    exact hz
  have hh := hin _ hw
  rw [hgen _ hw] at hh
  have hg : gen B ((R:ℂ)*z⁻¹) = z • resolvent A z := by
    unfold gen B
    rw [smul_smul, show (R:ℂ)*z⁻¹*(R:ℂ)⁻¹ = z⁻¹ by field_simp,
      inverse_eq A (inv_ne_zero hz0), inv_inv]
  change φ (gen B _ x) = _ at hh
  rw [hg] at hh
  change φ (z • (resolvent A z x)) = _ at hh
  rw [map_smul,smul_eq_mul] at hh
  have hM : (‖A^k‖:ℂ) = M * R^k := by
    rw [heq]; unfold M; push_cast; ring
  rw [hM, ← mul_right_inj' hz0, hh, mul_pow, pow_succ z⁻¹]
  field_simp

theorem crit_le_of_top {n : ℕ} (hn : 2 ≤ n) (dim : Module.finrank ℂ E = n) (A : E →L[ℂ] E)
    (h : FiniteK A) (he : ‖A^(n-1)‖ = Cstar n * K A) : crit (n-1) ≤ K A := by
  let := FiniteDimensional.completeSpace ℂ E
  let : Nontrivial E := Module.finrank_pos_iff.mp (by rw [dim]; omega)
  have hK : 0 < K A := (norm_pos_iff.mpr one_ne_zero).trans_le h.norm_one_le
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [Nat.add_sub_cancel] at *
  have hk : 0 < k := by omega
  have hkr : (0:ℝ) < k := by positivity
  have hR := outerRadius_gt hk
  have hs := h.hs hk
  have hC : outerRadius k ^ (k+1) * circleMax A (outerRadius k) = Cstar (k+1)*kappa A k := by
    rw [kappa, Cstar_succ, outerRadius, div_pow, pow_succ (k:ℝ)]
    field_simp
  have heq : ‖A^k‖ = outerRadius k ^ (k+1) * circleMax A (outerRadius k) := by
    apply le_antisymm (power_circle A k (by linarith) hs)
    rw [hC,he]
    exact mul_le_mul_of_nonneg_left (h.kappa_le hk) (Cstar_pos _).le
  obtain ⟨x,φ,hx,hφ,hrig⟩ := rigid_circle A (by linarith) hs heq
  -- differentiate the resolvent identity at `t = (k+2)/k`
  let t : ℝ := ((k:ℝ)+2)/k
  have ht1 : t - 1 = 2/k := by unfold t; field_simp; ring
  have ht : outerRadius k < t := by unfold t outerRadius; gcongr; norm_num
  have ht0 : 0 < t := by linarith
  have htn : ‖(t:ℂ)‖ = t := Complex.norm_of_nonneg ht0.le
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  let z : Exterior := ⟨t, by rw [htn]; linarith⟩
  let l := φ.comp (ContinuousLinearMap.apply ℂ E x)
  have hd1 : HasDerivAt (fun w : ℂ => l (resolvent A w)) (l (-resolvent A (t:ℂ)^2)) (t:ℂ) :=
    l.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_resolvent_const_left (h.regular z))
  have hd2 : HasDerivAt (fun w : ℂ => (‖A^k‖:ℂ) * w⁻¹^(k+1))
      ((‖A^k‖:ℂ) * (((k+1:ℕ):ℂ) * (t:ℂ)⁻¹^k * (-((t:ℂ)^2)⁻¹))) (t:ℂ) :=
    ((hasDerivAt_inv htc).fun_pow (k+1)).const_mul _
  have hev : (fun w : ℂ => l (resolvent A w)) =ᶠ[nhds (t:ℂ)]
      (fun w : ℂ => (‖A^k‖:ℂ) * w⁻¹^(k+1)) := by
    have ho : IsOpen {w : ℂ | outerRadius k < ‖w‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [ho.mem_nhds (show outerRadius k < ‖(t:ℂ)‖ by rwa [htn])] with w hw
    exact hrig w (le_of_lt hw)
  have hder := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have hnorm : ‖A^k‖ * (((k:ℝ)+1) * t⁻¹^(k+2)) ≤ ‖resolvent A (t:ℂ)‖^2 := by
    have h1 : ‖l (-resolvent A (t:ℂ)^2)‖ ≤ ‖resolvent A (t:ℂ)‖^2 := by
      change ‖φ ((-resolvent A (t:ℂ)^2) x)‖ ≤ _
      refine (φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans ?_)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hx,mul_one,norm_neg]
      exact norm_pow_le _ 2
    rw [hder] at h1
    refine le_of_eq_of_le ?_ h1
    have ha0 := norm_nonneg (A^k)
    generalize ‖A^k‖ = a at ha0
    rw [norm_mul,norm_mul,norm_mul,norm_neg,norm_inv,norm_pow,norm_pow,norm_inv,htn,
      Complex.norm_of_nonneg ha0,Complex.norm_natCast,pow_add,← inv_pow]
    push_cast
    ring
  have hres : (2/(k:ℝ)) * ‖resolvent A (t:ℂ)‖ ≤ K A := by
    have hh := h.le z
    change (‖(t:ℂ)‖ - 1) * ‖resolvent A (t:ℂ)‖ ≤ _ at hh
    rwa [htn,ht1] at hh
  have hsq := pow_le_pow_left₀ (by positivity) hres 2
  have hfin : (2/(k:ℝ))^2 * (Cstar (k+1) * K A * (((k:ℝ)+1) * t⁻¹^(k+2))) ≤ K A * K A := by
    rw [← he, ← pow_two]
    refine le_trans (mul_le_mul_of_nonneg_left hnorm (by positivity)) ?_
    rwa [← mul_pow]
  have hcr : crit k = (2/(k:ℝ))^2 * (Cstar (k+1) * (((k:ℝ)+1) * t⁻¹^(k+2))) := by
    unfold crit t
    rw [Cstar_succ, inv_div, div_pow, div_pow, div_pow, pow_succ ((k:ℝ)+1) (k+1), pow_add (k:ℝ) k 2]
    field_simp
    norm_num
  rw [hcr]
  refine le_of_mul_le_mul_right ?_ hK
  linarith

/-- Attainment in dimension `n` by any power forces the critical bound on `K(A)`. -/
theorem crit_necessary {n : ℕ} (hn : 2 ≤ n) (dim : Module.finrank ℂ E = n) (A : E →L[ℂ] E)
    (h : FiniteK A) (he : (⨆ k : ℕ, ‖A^k‖) = Cstar n * K A) : crit (n-1) ≤ K A := by
  let := FiniteDimensional.completeSpace ℂ E
  let : Nontrivial E := Module.finrank_pos_iff.mp (by rw [dim]; omega)
  have hk : 0 < K A := (norm_pos_iff.mpr one_ne_zero).trans_le h.norm_one_le
  apply crit_le_of_top hn dim A h
  have ha := finite_annihilated A
  rw [dim] at ha
  refine le_antisymm (pointwise_bound (by omega) ha h _) ?_
  by_contra! hmid
  have hm : 0 < n-1 := by omega
  let c := max (‖A^(n-1)‖) (max (Cstar (n-1) * K A) ((Cstar n - delta n)*K A))
  have hc : c < Cstar n * K A := max_lt hmid (max_lt
    (mul_lt_mul_of_pos_right (Cstar_strict (show 1 ≤ n-1 by omega) (show 1 ≤ n by omega)
      (by omega)) hk)
    (mul_lt_mul_of_pos_right (sub_lt_self _ (delta_pos hn)) hk))
  refine (lt_of_le_of_lt (ciSup_le fun k => ?_) hc).ne he
  rcases lt_trichotomy k (n-1) with hl|rfl|hl
  · exact (h.short k).trans ((mul_le_mul_of_nonneg_right
      (Cstar_strict.monotoneOn (Nat.succ_pos k) hm hl) hk.le).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  · exact le_max_left _ _
  · exact (h.long ha hn (by omega : n ≤ k)).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The exact threshold: attainment happens at level `L` for some `n`-dimensional norm
if and only if `4 (n/(n+1))^(n+1) ≤ L`. -/
theorem attained_iff {n : ℕ} (hn : 2 ≤ n) (L : ℝ) :
    (∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : FiniteDimensional ℂ E)
      (A : E →L[ℂ] E), Module.finrank ℂ E = n ∧ FiniteK A ∧ K A = L ∧
        (⨆ k : ℕ, ‖A^k‖) = Cstar n * L) ↔ 4*((n:ℝ)/(n+1))^(n+1) ≤ L := by
  have hcr : crit (n-1) = 4*((n:ℝ)/(n+1))^(n+1) := by
    obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    simp only [crit, Nat.add_sub_cancel]
    push_cast
    rw [show (k:ℝ)+1+1 = k+2 by ring]
  rw [← hcr]
  constructor
  · rintro ⟨E,_,_,_,A,hd,hf,rfl,hs⟩
    exact crit_necessary hn hd A hf hs
  · intro hL
    obtain ⟨hd,_,hf,hk,ht⟩ := theorem_1c_sharp hn hL
    refine ⟨Block (n-1) ⟨L,hL⟩, inferInstance, inferInstance, inferInstance, Block.J _ _,
      hd, hf, hk, ?_⟩
    let := FiniteDimensional.completeSpace ℂ (Block (n-1) ⟨L,hL⟩)
    have ha := finite_annihilated (Block.J (n-1) ⟨L,hL⟩)
    rw [hd] at ha
    have hp := pointwise_bound (by omega : 1 ≤ n) ha hf
    rw [hk] at hp
    exact le_antisymm (ciSup_le hp)
      (ht.symm.trans_le (le_ciSup (f := fun k : ℕ => ‖Block.J (n-1) ⟨L,hL⟩^k‖)
        ⟨_, Set.forall_mem_range.mpr hp⟩ (n-1)))
end Kreiss
