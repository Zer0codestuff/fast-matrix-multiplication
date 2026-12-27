import Kreiss.MainTheorem
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Continuous time. The backward Euler step `(1 - hA)⁻¹` has unit disc Kreiss constant at most the
half plane Kreiss constant of `A`, so the discrete theorem passes to `exp (tA)`. -/

noncomputable section
namespace Kreiss
open Filter Topology Asymptotics

section Euler
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- The left half plane resolvent condition with constant `M`. -/
structure HalfPlane (A : B) (M : ℝ) : Prop where
  regular : ∀ z : ℂ, 0 < z.re → z ∈ resolventSet ℂ A
  bound : ∀ z : ℂ, 0 < z.re → z.re * ‖resolvent A z‖ ≤ M

theorem HalfPlane.norm_one_le {A : B} {M : ℝ} (h : HalfPlane A M) : ‖(1:B)‖ ≤ M := by
  have hq (x : ℝ) (hx : 0 < x) : ‖(1:B)‖ ≤ M + M * ‖A‖ / x := by
    have hr : 0 < ((x:ℂ)).re := by simpa using hx
    have hi : resolvent A (x:ℂ) * (algebraMap ℂ B x - A) = 1 :=
      Ring.inverse_mul_cancel _ (h.regular _ hr)
    have hb := h.bound _ hr
    rw [Complex.ofReal_re] at hb
    have he : (1:B) = (x:ℂ) • resolvent A (x:ℂ) - resolvent A (x:ℂ) * A := by
      conv_lhs => rw [← hi]
      rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans ?_))
    · rwa [norm_smul, Complex.norm_of_nonneg hx.le]
    · rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hx).mpr hb) (norm_nonneg _)
  have ht : Tendsto (fun x : ℝ => M + M * ‖A‖ / x) atTop (𝓝 (M + 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).const_add _
  rw [add_zero] at ht
  exact ge_of_tendsto ht ((eventually_gt_atTop 0).mono hq)

def euler (A : B) (h : ℝ) : B := (h:ℂ)⁻¹ • resolvent A (h:ℂ)⁻¹

theorem HalfPlane.euler_inv {A : B} {M : ℝ} (hA : HalfPlane A M) {h : ℝ} (hh : 0 < h) :
    euler A h * (1 - (h:ℂ) • A) = 1 ∧ (1 - (h:ℂ) • A) * euler A h = 1 := by
  have h0 : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hu := hA.regular (h:ℂ)⁻¹ (by rw [← Complex.ofReal_inv, Complex.ofReal_re]; positivity)
  have he : (1:B) - (h:ℂ) • A = (h:ℂ) • (algebraMap ℂ B (h:ℂ)⁻¹ - A) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_inv_smul₀ h0]
  rw [he, euler, smul_mul_smul_comm, smul_mul_smul_comm, inv_mul_cancel₀ h0, mul_inv_cancel₀ h0,
    one_smul, one_smul]
  exact ⟨Ring.inverse_mul_cancel _ hu, Ring.mul_inverse_cancel _ hu⟩

/-- The transfer: `K((1 - hA)⁻¹) ≤ M` for every step `h > 0`. -/
theorem HalfPlane.euler_kreiss {A : B} {M : ℝ} (hA : HalfPlane A M) {h : ℝ} (hh : 0 < h) :
    FiniteK (euler A h) ∧ K (euler A h) ≤ M := by
  have key (z : Exterior) : z.val ∈ resolventSet ℂ (euler A h) ∧ weighted (euler A h) z ≤ M := by
    obtain ⟨z,hz⟩ := z
    have hzp : 0 < ‖z‖ := zero_lt_one.trans hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp hzp
    have h0 : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    obtain ⟨T,hT⟩ : ∃ T : B, T = euler A h := ⟨_, rfl⟩
    rw [← hT]
    let ζ : ℂ := (1 - z⁻¹) * ((h⁻¹:ℝ):ℂ)
    have hre : (1 - ‖z‖⁻¹) * h⁻¹ ≤ ζ.re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.sub_re, Complex.one_re]
      gcongr
      exact (Complex.re_le_norm _).trans_eq (norm_inv z)
    have hpos : 0 < (1 - ‖z‖⁻¹) * h⁻¹ :=
      mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hz)) (by positivity)
    have hζ := hpos.trans_le hre
    have hu := hA.regular ζ hζ
    obtain ⟨U,hU⟩ : ∃ U : B, U = (h:ℂ)⁻¹ • resolvent A ζ := ⟨_, rfl⟩
    have hD : (1:B) - (h:ℂ) • A - z⁻¹ • 1 = (h:ℂ) • (algebraMap ℂ B ζ - A) := by
      rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul,
        show (h:ℂ) * ζ = 1 - z⁻¹ by unfold ζ; push_cast; field_simp]
      module
    have hU1 : (1 - (h:ℂ) • A - z⁻¹ • 1) * U = 1 := by
      rw [hD, hU, smul_mul_smul_comm, mul_inv_cancel₀ h0, one_smul]
      exact Ring.mul_inverse_cancel _ hu
    have hU2 : U * (1 - (h:ℂ) • A - z⁻¹ • 1) = 1 := by
      rw [hD, hU, smul_mul_smul_comm, inv_mul_cancel₀ h0, one_smul]
      exact Ring.inverse_mul_cancel _ hu
    obtain ⟨hT1,hT2⟩ := hA.euler_inv hh
    rw [← hT] at hT1 hT2
    have e1 : U - z⁻¹ • (T * U) = T := by
      have hh := congrArg (fun x => T * x) hU1
      rw [mul_one, ← mul_assoc, mul_sub, hT1, mul_smul_comm, mul_one,
        sub_mul, one_mul, smul_mul_assoc] at hh
      exact hh
    have e2 : U - z⁻¹ • (U * T) = T := by
      have hh := congrArg (fun x => x * T) hU2
      rw [one_mul, mul_assoc, sub_mul, hT2, smul_mul_assoc, one_mul,
        mul_sub, mul_one, mul_smul_comm] at hh
      exact hh
    let R := z⁻¹ • (1:B) + (z⁻¹)^2 • U
    have hR1 : (algebraMap ℂ B z - T) * R = 1 := by
      unfold R
      rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      have hh := congrArg (fun x => z⁻¹ • x) e1
      simp only [smul_sub, smul_smul] at hh
      have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      have hz2 : z * (z⁻¹ * z⁻¹) = z⁻¹ := by field_simp
      simp only [mul_comm _ z, hz1, hz2, one_smul, ← hh, pow_two]
      abel
    have hR2 : R * (algebraMap ℂ B z - T) = 1 := by
      unfold R
      rw [Algebra.algebraMap_eq_smul_one, mul_sub, add_mul, add_mul]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      have hh := congrArg (fun x => z⁻¹ • x) e2
      simp only [smul_sub, smul_smul] at hh
      have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      have hz2 : z * (z⁻¹ * z⁻¹) = z⁻¹ := by field_simp
      simp only [hz1, hz2, one_smul, ← hh, pow_two]
      abel
    have hmem : z ∈ resolventSet ℂ T := isUnit_iff_exists.mpr ⟨R,hR1,hR2⟩
    refine ⟨hmem,?_⟩
    have hres : resolvent T z = R := (spectrum.resolvent_eq_iff_mul_left_eq_one hmem).mpr hR1
    change (‖z‖-1) * ‖resolvent T z‖ ≤ M
    rw [hres]
    have hM := hA.norm_one_le
    have hUn : (1-‖z‖⁻¹) * ‖U‖ ≤ M := by
      rw [hU, norm_smul, norm_inv, Complex.norm_of_nonneg hh.le, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hre (norm_nonneg _)).trans (hA.bound ζ hζ)
    have hRn : ‖R‖ ≤ ‖z‖⁻¹ * ‖(1:B)‖ + ‖z‖⁻¹^2 * ‖U‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, norm_pow, norm_inv]
    have hw : 0 < ‖z‖⁻¹ := by positivity
    have hw1 : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
    have hzw : (‖z‖-1) * ‖z‖⁻¹ = 1-‖z‖⁻¹ := by field_simp
    calc
      _ ≤ (‖z‖-1) * (‖z‖⁻¹ * ‖(1:B)‖ + ‖z‖⁻¹^2 * ‖U‖) :=
        mul_le_mul_of_nonneg_left hRn (by linarith)
      _ = (1-‖z‖⁻¹) * ‖(1:B)‖ + ‖z‖⁻¹ * ((1-‖z‖⁻¹) * ‖U‖) := by rw [← hzw]; ring
      _ ≤ (1-‖z‖⁻¹) * M + ‖z‖⁻¹ * M := by gcongr
      _ = M := by ring
  exact ⟨⟨fun z => (key z).1, ⟨M, Set.forall_mem_range.mpr fun z => (key z).2⟩⟩,
    ciSup_le fun z => (key z).2⟩

omit [NormedAlgebra ℂ B] in
private theorem pow_sub_le [NormOneClass B] (a b : B) {c : ℝ} (hc : 1 ≤ c) (ha : ‖a‖ ≤ c)
    (hb : ‖b‖ ≤ c) (n : ℕ) : ‖a^n - b^n‖ ≤ n * c^n * ‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : a^(n+1) - b^(n+1) = a^n*(a-b) + (a^n-b^n)*b := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [he]
    have h1 : ‖a^n‖ ≤ c^n := (norm_pow_le a n).trans (pow_le_pow_left₀ (norm_nonneg _) ha n)
    have hc0 : 0 ≤ c := by linarith
    calc
      _ ≤ c^n * ‖a-b‖ + (n * c^n * ‖a-b‖) * c :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
          ((norm_mul_le _ _).trans (mul_le_mul ih hb (norm_nonneg _) (by positivity))))
      _ ≤ c^(n+1) * ‖a-b‖ + (n * c^n * ‖a-b‖) * c := by
        gcongr
        · omega
      _ = _ := by push_cast; ring

theorem logF_lower {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/3) : 1 - 3/16*x^2 ≤ logF x := by
  let f := fun t => entropy t - 2*t + 3/8*t^3
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 x) : HasDerivAt f
      (Real.log (1+t) + Real.log (1-t) + 9/8*t^2) t := by
    refine (((entropy_deriv ht.1 (ht.2.trans hx')).fun_sub ((hasDerivAt_id' t).const_mul 2)).fun_add
      (((hasDerivAt_id' t).fun_pow 3).const_mul (3/8))).congr_deriv ?_
    norm_num
    ring
  have hm : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' := interior_subset ht
    have h3 : t^2 ≤ 1/9 := by nlinarith [ht'.1, ht'.2]
    rw [(hd t ht').deriv, ← Real.log_mul (by linarith [ht'.1]) (by linarith [ht'.2])]
    have h1 : 0 < (1+t)*(1-t) := by nlinarith
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have h4 : -(9/8)*t^2 ≤ 1 - ((1+t)*(1-t))⁻¹ := by
      rw [show 1 - ((1+t)*(1-t))⁻¹ = -t^2/((1+t)*(1-t)) by
        rw [eq_div_iff h1.ne', sub_mul, inv_mul_cancel₀ h1.ne']; ring, le_div_iff₀ h1]
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h3)]
    linarith
  have h := hm (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx.le
  have h0 : f 0 = 0 := by simp [f, entropy]
  rw [h0] at h
  unfold logF
  rw [le_div_iff₀ (by positivity)]
  simp only [f] at h
  nlinarith

theorem euler_limit [NormOneClass B] [CompleteSpace B] (X : B) :
    Tendsto (fun N : ℕ => (1 + ((N:ℂ))⁻¹ • X)^N) atTop (𝓝 (NormedSpace.exp X)) := by
  let a := fun N : ℕ => NormedSpace.exp (((N:ℂ))⁻¹ • X)
  let b := fun N : ℕ => 1 + ((N:ℂ))⁻¹ • X
  let e := fun N : ℕ => ‖a N - b N‖
  have hs : Tendsto (fun N : ℕ => ((N:ℂ))⁻¹ • X) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const X
  have ho : (fun N : ℕ => a N - b N) =o[atTop] (fun N : ℕ => ((N:ℂ))⁻¹ • X) := by
    have h := (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := B)).isLittleO.comp_tendsto hs
    refine h.congr (fun N => ?_) (fun N => ?_)
    · simp [a,b,NormedSpace.exp_zero]; abel
    · simp
  have he : Tendsto (fun N : ℕ => (N:ℝ) * e N) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp : 0 < ε / (‖X‖+1) := by positivity
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp ((ho.def hp).and (eventually_gt_atTop 0))
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨h1,h2⟩ := hN₀ N hN
    have h2' : (0:ℝ) < N := by exact_mod_cast h2
    rw [norm_smul, norm_inv, Complex.norm_natCast] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg h2'.le (norm_nonneg _))]
    calc
      _ ≤ (N:ℝ) * (ε/(‖X‖+1) * ((N:ℝ)⁻¹ * ‖X‖)) := mul_le_mul_of_nonneg_left h1 h2'.le
      _ = ε * (‖X‖/(‖X‖+1)) := by field_simp
      _ < ε := mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).mpr (by linarith))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ => (N:ℝ) * e N * Real.exp (‖X‖ + N * e N)) atTop (𝓝 0) := by
    simpa using he.mul ((Real.continuous_exp.tendsto _).comp (he.const_add ‖X‖))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let c := 1 + (N:ℝ)⁻¹ * ‖X‖ + e N
  have hx : 0 ≤ (N:ℝ)⁻¹ * ‖X‖ := by positivity
  have he0 : 0 ≤ e N := norm_nonneg _
  have hb : ‖b N‖ ≤ 1 + (N:ℝ)⁻¹ * ‖X‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_one, norm_smul, norm_inv, Complex.norm_natCast]
  have ha : ‖a N‖ ≤ c := by
    have := norm_add_le (a N - b N) (b N)
    rw [sub_add_cancel] at this
    unfold c; change _ ≤ e N + _ at this; linarith
  have hh := pow_sub_le (a N) (b N) (c := c) (by unfold c; linarith) ha
    (hb.trans (by unfold c; linarith)) N
  have hexp : a N ^ N = NormedSpace.exp X := by
    let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
    unfold a
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hNc,
      one_smul]
  rw [← hexp, norm_sub_rev]
  refine hh.trans ?_
  have hcN : c^N ≤ Real.exp (‖X‖ + N * e N) := by
    have h1 : c ≤ Real.exp ((N:ℝ)⁻¹ * ‖X‖ + e N) := by
      have := Real.add_one_le_exp ((N:ℝ)⁻¹ * ‖X‖ + e N)
      unfold c; linarith
    refine (pow_le_pow_left₀ (by unfold c; linarith) h1 N).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  calc
    _ ≤ (N:ℝ) * Real.exp (‖X‖ + N * e N) * e N := by gcongr
    _ = _ := by ring

/-- Any bound for the high powers of all Euler steps passes to the semigroup. -/
theorem HalfPlane.exp_le [NormOneClass B] [CompleteSpace B] {A : B} {M C : ℝ}
    (hA : HalfPlane A M) (N₀ : ℕ)
    (hC : ∀ h : ℝ, 0 < h → ∀ N : ℕ, N₀ ≤ N → ‖euler A h ^ N‖ ≤ C) {t : ℝ} (ht : 0 < t) :
    ‖NormedSpace.exp ((t:ℂ) • A)‖ ≤ C := by
  let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  let X := (t:ℂ) • A
  have hl := ((euler_limit (-X)).mul_const (NormedSpace.exp X)).norm.const_mul C
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl X)), neg_add_cancel,
    NormedSpace.exp_zero, norm_one, mul_one] at hl
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop (max 1 N₀)] with N hN
  have hN1 : 0 < N := (le_max_left _ _).trans hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN1
  have hh : 0 < t/N := by positivity
  obtain ⟨h1,h2⟩ := hA.euler_inv hh
  have hb : (1:B) + ((N:ℂ))⁻¹ • (-X) = 1 - ((t/N:ℝ):ℂ) • A := by
    unfold X
    rw [smul_neg, smul_smul, ← sub_eq_add_neg]
    congr 2
    push_cast
    ring
  rw [hb]
  have hc : Commute (euler A (t/N)) (1 - ((t/N:ℝ):ℂ) • A) := h1.trans h2.symm
  calc
    ‖NormedSpace.exp X‖ = ‖euler A (t/N)^N * ((1 - ((t/N:ℝ):ℂ) • A)^N * NormedSpace.exp X)‖ := by
      rw [← mul_assoc, ← hc.mul_pow, h1, one_pow, one_mul]
    _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (hC _ hh N ((le_max_right _ _).trans hN)) (norm_nonneg _))
end Euler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The sharp discrete constant bounds the exponential in every dimension. -/
theorem exp_bound {n : ℕ} (hn : 1 ≤ n) (dim : Module.finrank ℂ E = n) {A : E →L[ℂ] E} {M : ℝ}
    (hA : HalfPlane A M) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t:ℂ) • A)‖ ≤ Cstar n * M := by
  let := FiniteDimensional.completeSpace ℂ E
  let : Nontrivial E := Module.finrank_pos_iff.mp (by rw [dim]; omega)
  have hM := hA.norm_one_le
  rcases ht.eq_or_lt with rfl|ht
  · have hc : 1 ≤ Cstar n := Cstar_one ▸ Cstar_strict.monotoneOn (show 1 ≤ 1 from le_rfl) hn hn
    rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
    exact hM.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hM) hc)
  refine hA.exp_le 0 (fun h hh N _ => ?_) ht
  obtain ⟨hf,hk⟩ := hA.euler_kreiss hh
  exact (pointwise_bound hn (dim ▸ finite_annihilated _) hf N).trans
    (mul_le_mul_of_nonneg_left hk (Cstar_pos _).le)

/-- A strictly smaller constant for the exponential when `n ≥ 2`. -/
theorem exp_bound_strict {n : ℕ} (hn : 2 ≤ n) (dim : Module.finrank ℂ E = n) {A : E →L[ℂ] E}
    {M : ℝ} (hA : HalfPlane A M) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t:ℂ) • A)‖ ≤ Real.exp 1 * (n - 1/2 - 1/(16*n)) * M := by
  let := FiniteDimensional.completeSpace ℂ E
  let : Nontrivial E := Module.finrank_pos_iff.mp (by rw [dim]; omega)
  have hM := hA.norm_one_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hg : 1/(16*(n:ℝ)) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hp : 0 < (n:ℝ) - 1/2 - 1/(16*n) := by linarith
  rcases ht.eq_or_lt with rfl|ht
  · rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
    refine hM.trans (le_mul_of_one_le_left hM0 ?_)
    have := Real.add_one_le_exp 1
    nlinarith
  refine hA.exp_le n (fun h hh k hk => ?_) ht
  obtain ⟨hf,hK⟩ := hA.euler_kreiss hh
  have hk0 : 0 < k := by omega
  refine (long_circle_of (dim ▸ finite_annihilated _) hn hk (hf.hs hk0)
    (D := Real.exp 1 * (n - 1/2 - 1/(16*n))) fun c hc => ?_).trans
    (mul_le_mul_of_nonneg_left ((hf.kappa_le hk0).trans hK) (by positivity))
  rw [le_div_iff₀ (Cstar_pos _), ← F_eq (by omega : 1 ≤ k+1)]
  have hF := F_lt_exp (show 2 ≤ k+1 by omega)
  have hF0 := F_pos (show 1 ≤ k+1 by omega)
  push_cast
  calc
    c * (F (k+1) * ((k:ℝ)+1-1/2)) = F (k+1) * ((k+1/2)*c) := by ring
    _ ≤ F (k+1) * (n - 1/2 - 1/(16*n)) := mul_le_mul_of_nonneg_left (by linarith) hF0.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hF.le hp.le

/-- The constant of `exp_bound_strict` lies strictly below the discrete one. -/
theorem exp_constant_lt {n : ℕ} (hn : 2 ≤ n) :
    Real.exp 1 * ((n:ℝ) - 1/2 - 1/(16*n)) < Cstar n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  -- let `N → ∞` in `F N * (n - 1/2 - LambdaStar n N) = Cstar n`
  have hF := F_pos (show 1 ≤ n by omega)
  have hlog : 1 - Real.log (F n) ≤ 2/11 * (y n)^2 := by
    have ht : Tendsto (fun N : ℕ => Real.log (F N)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ => 1 - 3/16*(y N)^2) atTop (𝓝 1) := by
        have hy : Tendsto y atTop (𝓝 0) := by
          refine squeeze_zero' ((eventually_ge_atTop 2).mono fun N hN => (y_bounds hN).1.le)
            ((eventually_ge_atTop 2).mono fun N hN => ?_) tendsto_one_div_atTop_nhds_zero_nat
          have : (2:ℝ) ≤ N := by exact_mod_cast hN
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
        simpa using ((hy.pow 2).const_mul (3/16)).const_sub 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
        ((eventually_ge_atTop 2).mono fun N hN => ?_)
        ((eventually_ge_atTop 2).mono fun N hN => ?_)
      · obtain ⟨ha,hb⟩ := y_bounds hN
        rw [logF_eq hN]
        exact logF_lower ha hb
      · rw [← Real.log_exp 1]
        exact Real.log_le_log (F_pos (by omega)) (F_lt_exp hN).le
    refine le_of_tendsto (ht.sub_const _) ((eventually_gt_atTop n).mono fun N hN => ?_)
    have := (F_difference hn hN).2
    nlinarith [sq_nonneg (y N)]
  have h1 : Real.exp 1 * (1 - 2/11*(y n)^2) ≤ F n := by
    rw [← Real.exp_log hF]
    have h2 := Real.add_one_le_exp (Real.log (F n) - 1)
    calc
      _ ≤ Real.exp 1 * Real.exp (Real.log (F n) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  rw [← F_eq (by omega : 1 ≤ n)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ (n:ℝ)-1/2))
  rw [mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have he : 2/11*(y n)^2*((n:ℝ)-1/2) = 1/(11*(2*n-1)) := by
    have h1 : 2*(n:ℝ)-1 ≠ 0 := by linarith
    unfold y
    field_simp
  have h3 : 1/(11*(2*(n:ℝ)-1)) < 1/(16*n) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith
end Kreiss
