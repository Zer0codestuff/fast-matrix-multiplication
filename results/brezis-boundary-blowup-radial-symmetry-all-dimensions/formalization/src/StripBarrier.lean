import Barrier

open Filter
open scoped Topology InnerProductSpace Laplacian BigOperators
namespace Brezis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Affine test functions have zero Laplacian. -/
theorem laplacian_affine (L : E →L[ℝ] ℝ) (c : ℝ) (x : E) :
    (Δ (fun y => L y + c)) x = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have h : fderiv ℝ (fun y => L y+c) = fun _ => L := by
    funext y
    rw [fderiv_add_const, ContinuousLinearMap.fderiv]
  simp [iteratedFDeriv_two_apply,h]

noncomputable def seamArg (e : E) (l d : ℝ) (x : E) : ℝ :=
  (l-⟪e,x⟫_ℝ)/d

noncomputable def shellArg (R d : ℝ) (x : E) : ℝ :=
  (‖x‖^2-R^2)/(R*d)

noncomputable def stripBarrier (e : E) (l R d : ℝ) (x : E) : ℝ :=
  3-Real.exp (seamArg e l d x)-Real.exp (shellArg R d x)

theorem seamArg_affine (e : E) (l d : ℝ) :
    seamArg e l d = fun y => ((-d⁻¹) • (innerSL ℝ e)) y + l/d := by
  funext y
  simp [seamArg, div_eq_mul_inv]
  ring

theorem seamArg_smooth (e : E) (l d : ℝ) (x : E) :
    ContDiffAt ℝ 2 (seamArg e l d) x := by
  rw [seamArg_affine]
  fun_prop

theorem seamArg_laplacian (e : E) (l d : ℝ) (x : E) :
    (Δ (seamArg e l d)) x = 0 := by
  rw [seamArg_affine]
  exact laplacian_affine _ _ _

theorem seamArg_gradientSquare (e : E) (l d : ℝ) (x : E) (he : ‖e‖ = 1) :
    gradientSquare (seamArg e l d) x = 1/d^2 := by
  rw [seamArg_affine]
  unfold gradientSquare
  simp only [fderiv_add_const, ContinuousLinearMap.fderiv]
  change (∑ i, ((-d⁻¹)*⟪e,(stdOrthonormalBasis ℝ E) i⟫_ℝ)^2) = _
  simp only [mul_pow, neg_sq, ← Finset.mul_sum]
  rw [OrthonormalBasis.sum_sq_inner_left, he]
  simp [inv_pow, one_div]

theorem shellArg_smooth (R d : ℝ) (x : E) :
    ContDiffAt ℝ 2 (shellArg R d) x := by
  have h : shellArg (E:=E) R d = (R*d)⁻¹ • ((fun y : E => ‖y‖^2) - (fun _ => R^2)) := by
    funext y
    simp [shellArg,div_eq_mul_inv,mul_comm]
  rw [h]
  exact ((contDiff_norm_sq (𝕜:=ℝ) (E:=E)).contDiffAt (x:=x).sub (contDiffAt_const (c:=R^2))).const_smul ((R*d)⁻¹)

theorem shellArg_laplacian (R d : ℝ) (x : E) (hR : 0 < R) (hd : 0 < d) :
    (Δ (shellArg (E:=E) R d)) x = 2*(Module.finrank ℝ E : ℝ)/(R*d) := by
  have h : shellArg (E:=E) R d = (R*d)⁻¹ • ((fun y : E => ‖y‖^2) - (fun _ => R^2)) := by
    funext y
    simp [shellArg,div_eq_mul_inv,mul_comm]
  rw [h,InnerProductSpace.laplacian_smul]
  · rw [((contDiff_norm_sq (𝕜:=ℝ) (E:=E)).contDiffAt (x:=x)).laplacian_sub (contDiffAt_const (c:=R^2))]
    rw [InnerProductSpace.laplacian_const, laplacian_norm_sq]
    simp [div_eq_mul_inv,mul_comm]
  · exact (contDiff_norm_sq (𝕜:=ℝ) (E:=E)).contDiffAt (x:=x) |>.sub (contDiffAt_const (c:=R^2))

theorem gradientSquare_nonneg (u : E → ℝ) (x : E) :
    0 ≤ gradientSquare u x := by
  unfold gradientSquare
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem stripBarrier_smooth (e : E) (l R d : ℝ) (x : E) :
    ContDiffAt ℝ 2 (stripBarrier e l R d) x := by
  exact (contDiffAt_const.sub ((seamArg_smooth e l d x).exp)).sub
    ((shellArg_smooth R d x).exp)

theorem stripBarrier_bounds (e : E) (l R d : ℝ) (x : E)
    (hR : 0 < R) (hd : 0 < d) (hx : ‖x‖ ≤ R) (hs : l ≤ ⟪e,x⟫_ℝ) :
    1 ≤ stripBarrier e l R d x ∧ stripBarrier e l R d x ≤ 3 := by
  have ha : seamArg e l d x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hd.le
  have hb : shellArg R d x ≤ 0 := by
    unfold shellArg
    apply div_nonpos_of_nonpos_of_nonneg _ (mul_nonneg hR.le hd.le)
    nlinarith [norm_nonneg x]
  have ha' := Real.exp_le_one_iff.mpr ha
  have hb' := Real.exp_le_one_iff.mpr hb
  have hpa := Real.exp_pos (seamArg e l d x)
  have hpb := Real.exp_pos (shellArg R d x)
  unfold stripBarrier
  constructor <;> linarith

theorem stripBarrier_laplacian (e : E) (l R d : ℝ) (x : E)
    (he : ‖e‖=1) (hR : 0 < R) (hd : 0 < d) :
    (Δ (stripBarrier e l R d)) x =
    -(Real.exp (seamArg e l d x)/d^2) -
    Real.exp (shellArg R d x) *
      (gradientSquare (shellArg R d) x + 2*(Module.finrank ℝ E : ℝ)/(R*d)) := by
  let A : E → ℝ := fun y => Real.exp (seamArg e l d y)
  let B : E → ℝ := fun y => Real.exp (shellArg R d y)
  let K : E → ℝ := fun _ => 3
  have hc : ContDiffAt ℝ 2 K x := contDiffAt_const
  have ha : ContDiffAt ℝ 2 A x := (seamArg_smooth e l d x).exp
  have hb : ContDiffAt ℝ 2 B x := (shellArg_smooth R d x).exp
  have hmain : (Δ (K-A-B)) x = (Δ (K-A)) x - (Δ B) x :=
    (hc.sub ha).laplacian_sub hb
  have hfirst : (Δ (K-A)) x = (Δ K) x - (Δ A) x := hc.laplacian_sub ha
  change (Δ (K-A-B)) x = _
  rw [hmain,hfirst]
  dsimp only [K,A,B]
  rw [InnerProductSpace.laplacian_const,
      laplacian_exp_comp _ x (seamArg_smooth e l d x),
      laplacian_exp_comp _ x (shellArg_smooth R d x),
      seamArg_gradientSquare e l d x he, seamArg_laplacian,
      shellArg_laplacian R d x hR hd]
  simp only [Pi.zero_apply]
  ring

/-- On the seam or spherical collar, the explicit barrier has the requisite
    strict negative Laplacian.  The bounds on d are independent of the plane. -/
theorem stripBarrier_strict (e : E) (l R d C : ℝ) (x : E)
    (he : ‖e‖=1) (hR : 0 < R) (hd : 0 < d) (hC : 0 ≤ C)
    (hn : 0 < Module.finrank ℝ E)
    (hx : ‖x‖ ≤ R) (hs : l ≤ ⟪e,x⟫_ℝ)
    (hsmall₁ : 3*C < Real.exp (-3)/d^2)
    (hsmall₂ : 3*C < Real.exp (-4)*(2*(Module.finrank ℝ E : ℝ)/(R*d)))
    (hcollar : ⟪e,x⟫_ℝ-l ≤ 3*d ∨ R-2*d ≤ ‖x‖) :
    (Δ (stripBarrier e l R d)) x < -(C*stripBarrier e l R d x) := by
  have hb := (stripBarrier_bounds e l R d x hR hd hx hs).2
  have hCb : C*stripBarrier e l R d x ≤ C*3 := mul_le_mul_of_nonneg_left hb hC
  rw [stripBarrier_laplacian e l R d x he hR hd]
  have hn' : 0 ≤ (Module.finrank ℝ E : ℝ) := by positivity
  have hG := gradientSquare_nonneg (shellArg R d) x
  have hpa : 0 ≤ Real.exp (seamArg e l d x)/d^2 := by positivity
  have hpb : 0 ≤ Real.exp (shellArg R d x) *
      (gradientSquare (shellArg R d) x + 2*(Module.finrank ℝ E : ℝ)/(R*d)) := by positivity
  rcases hcollar with h | h
  · have hh : -3 ≤ seamArg e l d x := by
      unfold seamArg
      apply (le_div_iff₀ hd).mpr
      linarith
    have hh' := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hh) (sq_nonneg d)
    linarith
  · have hh : -4 ≤ shellArg R d x := by
      unfold shellArg
      apply (le_div_iff₀ (mul_pos hR hd)).mpr
      have hgap : R-‖x‖ ≤ 2*d := by linarith
      have hsum : R+‖x‖ ≤ 2*R := by linarith
      have hmul := mul_le_mul hgap hsum (by positivity : 0 ≤ R+‖x‖) (by positivity : 0 ≤ 2*d)
      nlinarith
    have hcoef : 0 ≤ 2*(Module.finrank ℝ E : ℝ)/(R*d) := by positivity
    have h1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) hcoef
    have h2 := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hG : 2*(Module.finrank ℝ E : ℝ)/(R*d) ≤ _) (Real.exp_nonneg (shellArg R d x))
    linarith

/-- Actual compact cap, including plane and spherical boundary. -/
def closedCap (e : E) (l R : ℝ) : Set E :=
  {x | ‖x‖ ≤ R ∧ l ≤ ⟪e,x⟫_ℝ}

/-- The strip barrier implies the maximum principle whenever every possible
    negative point lies in the prescribed two narrow boundary collars. -/
theorem cap_strip_maximum (e : E) (l R d C : ℝ) (w : E → ℝ)
    (he : ‖e‖=1) (hR : 0 < R) (hd : 0 < d) (hC : 0 ≤ C)
    (hn : 0 < Module.finrank ℝ E)
    (hsmall₁ : 3*C < Real.exp (-3)/d^2)
    (hsmall₂ : 3*C < Real.exp (-4)*(2*(Module.finrank ℝ E : ℝ)/(R*d)))
    (hw : ContinuousOn w (closedCap e l R))
    (hboundary : ∀ x ∈ closedCap e l R, ‖x‖=R ∨ ⟪e,x⟫_ℝ=l → 0 ≤ w x)
    (hcore : ∀ x ∈ closedCap e l R,
      3*d < ⟪e,x⟫_ℝ-l → ‖x‖ < R-2*d → 0 ≤ w x)
    (hint : ∀ x, ‖x‖ < R → l < ⟪e,x⟫_ℝ →
      ContDiffAt ℝ 2 w x ∧ (Δ w) x ≤ C*|w x|) :
    ∀ x ∈ closedCap e l R, 0 ≤ w x := by
  intro x hx
  by_contra hneg
  have hxneg : w x < 0 := lt_of_not_ge hneg
  let K := closedCap e l R
  let ψ := stripBarrier e l R d
  have hK : IsCompact K := by
    have hh : K = Metric.closedBall (0:E) R ∩ {x : E | l ≤ ⟪e,x⟫_ℝ} := by
      ext y
      simp [K,closedCap,Metric.mem_closedBall,dist_zero_right]
    rw [hh]
    have hc : Continuous (fun x : E => ⟪e,x⟫_ℝ) := (innerSL ℝ e).continuous
    exact (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const hc)
  have hψ : ∀ y ∈ K, 0 < ψ y := by
    intro y hy
    exact lt_of_lt_of_le (by norm_num) (stripBarrier_bounds e l R d y hR hd hy.1 hy.2).1
  have hcont : ContinuousOn (fun y => w y/ψ y) K := by
    apply hw.div
    · exact fun y _ => (stripBarrier_smooth e l R d y).continuousAt.continuousWithinAt
    · exact fun y hy => (hψ y hy).ne'
  obtain ⟨y,hy,hmin⟩ := hK.exists_isMinOn ⟨x,hx⟩ hcont
  have hnratio := lt_of_le_of_lt (hmin hx) (div_neg_of_neg_of_pos hxneg (hψ x hx))
  have hyneg : w y < 0 := by
    by_contra hh
    exact (not_lt_of_ge (div_nonneg (le_of_not_gt hh) (hψ y hy).le)) hnratio
  have hyR : ‖y‖ < R := lt_of_le_of_ne hy.1 (by
    intro h
    exact (not_lt_of_ge (hboundary y hy (Or.inl h))) hyneg)
  have hye : l < ⟪e,y⟫_ℝ := lt_of_le_of_ne hy.2 (by
    intro h
    exact (not_lt_of_ge (hboundary y hy (Or.inr h.symm))) hyneg)
  have hcol : ⟪e,y⟫_ℝ-l ≤ 3*d ∨ R-2*d ≤ ‖y‖ := by
    by_contra h
    push_neg at h
    exact (not_lt_of_ge (hcore y hy h.1 h.2)) hyneg
  have hKnh : K ∈ 𝓝 y := by
    have hr : ∀ᶠ z : E in 𝓝 y, ‖z‖ < R := continuous_norm.continuousAt.eventually (Iio_mem_nhds hyR)
    have hs : ∀ᶠ z : E in 𝓝 y, l < ⟪e,z⟫_ℝ := (innerSL ℝ e).continuous.continuousAt.eventually (Ioi_mem_nhds hye)
    filter_upwards [hr,hs] with z hz hz'
    exact ⟨hz.le,hz'.le⟩
  have hi := hint y hyR hye
  have hdw : (Δ w) y ≤ C*(-w y) := by simpa [abs_of_neg hyneg] using hi.2
  exact positive_barrier_impossible_negative_minimum w ψ y C hi.1
    (stripBarrier_smooth e l R d y) (hψ y hy) hyneg (hmin.isLocalMin hKnh) hdw
    (stripBarrier_strict e l R d C y he hR hd hC hn hy.1 hy.2 hsmall₁ hsmall₂ hcol)

end Brezis
