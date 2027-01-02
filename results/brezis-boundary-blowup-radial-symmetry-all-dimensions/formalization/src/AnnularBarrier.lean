import StripBarrier

open Filter Set
open scoped Topology InnerProductSpace Laplacian BigOperators
namespace Brezis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def annularArg (a : E) (A : ℝ) (x : E) : ℝ := -A*‖x-a‖^2

noncomputable def annularBarrier (a : E) (A R : ℝ) (x : E) : ℝ :=
  Real.exp (annularArg a A x)-Real.exp (-A*R^2)

theorem annularArg_smooth (a : E) (A : ℝ) (x : E) :
    ContDiffAt ℝ 2 (annularArg a A) x := by
  unfold annularArg
  exact ((contDiff_norm_sq (𝕜:=ℝ) (E:=E)).contDiffAt.comp x
    (contDiffAt_id.sub contDiffAt_const)).const_smul (-A)

theorem annularArg_fderiv (a : E) (A : ℝ) (x : E) :
    fderiv ℝ (annularArg a A) x = (-2*A) • innerSL ℝ (x-a) := by
  have hc : HasFDerivAt (fun y : E => y-a) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const a
  have hh := hc.norm_sq.const_smul (-A)
  have hd : HasFDerivAt (annularArg a A) ((-2*A) • innerSL ℝ (x-a)) x := by
    apply hh.congr_fderiv
    ext z
    simp [two_smul]
    ring
  exact hd.fderiv

theorem annularArg_gradientSquare (a : E) (A : ℝ) (x : E) :
    gradientSquare (annularArg a A) x = 4*A^2*‖x-a‖^2 := by
  unfold gradientSquare
  rw [annularArg_fderiv]
  change (∑ i, ((-2*A)*⟪x-a,(stdOrthonormalBasis ℝ E) i⟫_ℝ)^2) = _
  simp only [mul_pow,neg_sq,← Finset.mul_sum]
  rw [OrthonormalBasis.sum_sq_inner_left]
  ring

theorem annularArg_laplacian (a : E) (A : ℝ) (x : E) :
    (Δ (annularArg a A)) x = -2*A*(Module.finrank ℝ E : ℝ) := by
  let g : E → ℝ := fun y => ‖y-a‖^2
  have hg : ContDiffAt ℝ 2 g x :=
    (contDiff_norm_sq (𝕜:=ℝ) (E:=E)).contDiffAt.comp x
      (contDiffAt_id.sub contDiffAt_const)
  change (Δ ((-A) • g)) x = _
  rw [InnerProductSpace.laplacian_smul (-A) hg]
  have hlap : (Δ g) x = 2*(Module.finrank ℝ E : ℝ) := by
    have hh : g = fun y : E => ‖y+(-a)‖^2 := by funext y; simp [g,sub_eq_add_neg]
    rw [hh]
    exact (InnerProductSpace.laplacian_comp_add_const (f:=fun y : E => ‖y‖^2) (x:=x) (k:=-a)).trans (laplacian_norm_sq (x+(-a)))
  simp [hlap]
  ring

theorem annularBarrier_smooth (a : E) (A R : ℝ) (x : E) :
    ContDiffAt ℝ 2 (annularBarrier a A R) x :=
  (annularArg_smooth a A x).exp.sub contDiffAt_const

theorem annularBarrier_laplacian (a : E) (A R : ℝ) (x : E) :
    (Δ (annularBarrier a A R)) x = Real.exp (annularArg a A x) *
       (4*A^2*‖x-a‖^2-2*A*(Module.finrank ℝ E : ℝ)) := by
  let g : E → ℝ := fun y => Real.exp (annularArg a A y)
  let c : E → ℝ := fun _ => Real.exp (-A*R^2)
  have hg : ContDiffAt ℝ 2 g x := (annularArg_smooth a A x).exp
  have hc : ContDiffAt ℝ 2 c x := contDiffAt_const
  change (Δ (g-c)) x = _
  rw [hg.laplacian_sub hc]
  dsimp only [g,c]
  rw [InnerProductSpace.laplacian_const, laplacian_exp_comp _ x (annularArg_smooth a A x),
    annularArg_gradientSquare a A x, annularArg_laplacian a A x]
  simp only [Pi.zero_apply]
  ring

theorem annularBarrier_nonneg (a : E) (A R : ℝ) (x : E) (hA : 0 < A)
    (hx : ‖x-a‖ ≤ R) : 0 ≤ annularBarrier a A R x := by
  unfold annularBarrier annularArg
  apply sub_nonneg.mpr (Real.exp_le_exp.mpr _)
  have hs : ‖x-a‖^2 ≤ R^2 := by nlinarith [norm_nonneg (x-a)]
  nlinarith [mul_le_mul_of_nonneg_left hs hA.le]

theorem annularBarrier_positive (a : E) (A R : ℝ) (x : E) (hA : 0 < A)
    (hx : ‖x-a‖ < R) : 0 < annularBarrier a A R x := by
  unfold annularBarrier annularArg
  apply sub_pos.mpr (Real.exp_lt_exp.mpr _)
  have hs : ‖x-a‖^2 < R^2 := by nlinarith [norm_nonneg (x-a)]
  nlinarith [mul_lt_mul_of_pos_left hs hA]

theorem annularBarrier_boundary (a : E) (A R : ℝ) (x : E)
    (hx : ‖x-a‖ = R) : annularBarrier a A R x=0 := by
  simp [annularBarrier,annularArg,hx]

/-- For sufficiently large A, the actual exponential radius barrier is a
    subsolution of the linear operator Δ-C on the outer half-annulus. -/
theorem annularBarrier_subsolution (a : E) (A R C : ℝ) (x : E)
    (hA : 0 < A) (hR : 0 < R) (hC : 0 ≤ C)
    (hlarge : C ≤ A^2*R^2-2*A*(Module.finrank ℝ E : ℝ))
    (hx : R/2 ≤ ‖x-a‖) :
    C*annularBarrier a A R x ≤ (Δ (annularBarrier a A R)) x := by
  rw [annularBarrier_laplacian]
  unfold annularBarrier
  have hs : R^2 ≤ 4*‖x-a‖^2 := by nlinarith [norm_nonneg (x-a)]
  have hs' := mul_le_mul_of_nonneg_left hs (sq_nonneg A)
  have hcoef : C ≤ 4*A^2*‖x-a‖^2-2*A*(Module.finrank ℝ E : ℝ) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hcoef (Real.exp_nonneg (annularArg a A x))
  have h2 := mul_nonneg hC (Real.exp_nonneg (-A*R^2))
  nlinarith

def closedAnnulus (a : E) (R : ℝ) : Set E :=
  {x | R/2 ≤ ‖x-a‖ ∧ ‖x-a‖ ≤ R}

/-- Scalar comparison on the concrete compact annulus. -/
theorem annular_compare (a : E) (A R C ε : ℝ) (w : E → ℝ)
    (hA : 0 < A) (hR : 0 < R) (hC : 0 < C) (hε : 0 < ε)
    (hlarge : C ≤ A^2*R^2-2*A*(Module.finrank ℝ E : ℝ))
    (hw : ContinuousOn w (closedAnnulus a R))
    (hb : ∀ x ∈ closedAnnulus a R, ‖x-a‖=R/2 ∨ ‖x-a‖=R →
      ε*annularBarrier a A R x ≤ w x)
    (hPDE : ∀ x, R/2 < ‖x-a‖ → ‖x-a‖ < R →
      ContDiffAt ℝ 2 w x ∧ (Δ w) x ≤ C*w x) :
    ∀ x ∈ closedAnnulus a R, ε*annularBarrier a A R x ≤ w x := by
  intro x hx
  by_contra hn
  let K := closedAnnulus a R
  let v : E → ℝ := annularBarrier a A R
  let z : E → ℝ := w - ε • v
  have hK : IsCompact K := by
    have hh : K = Metric.closedBall a R ∩ {y : E | R/2 ≤ ‖y-a‖} := by
      ext y
      simp only [K,closedAnnulus,mem_setOf_eq,mem_inter_iff,Metric.mem_closedBall,dist_eq_norm]
      tauto
    rw [hh]
    have hc : Continuous (fun y : E => ‖y-a‖) := (continuous_id.sub continuous_const).norm
    exact (isCompact_closedBall a R).inter_right (isClosed_le continuous_const hc)
  have hc : ContinuousOn z K := hw.sub (fun y _ =>
    ((annularBarrier_smooth a A R y).const_smul ε).continuousAt.continuousWithinAt)
  obtain ⟨y,hy,hmin⟩ := hK.exists_isMinOn ⟨x,hx⟩ hc
  have hxz : z x < 0 := sub_neg.mpr (lt_of_not_ge hn)
  have hyz : z y < 0 := lt_of_le_of_lt (hmin hx) hxz
  have hyl : R/2 < ‖y-a‖ := lt_of_le_of_ne hy.1 (by
    intro he
    have h := hb y hy (Or.inl he.symm)
    change w y-ε*v y < 0 at hyz
    linarith)
  have hyr : ‖y-a‖ < R := lt_of_le_of_ne hy.2 (by
    intro he
    have h := hb y hy (Or.inr he)
    change w y-ε*v y < 0 at hyz
    linarith)
  have hnh : K ∈ 𝓝 y := by
    have hc : Continuous (fun y : E => ‖y-a‖) := (continuous_id.sub continuous_const).norm
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hyl),
      hc.continuousAt.eventually (Iio_mem_nhds hyr)] with q hq hq'
    exact ⟨hq.le,hq'.le⟩
  have hv : ContDiffAt ℝ 2 v y := annularBarrier_smooth a A R y
  have hw' := hPDE y hyl hyr
  have hΔ := laplacian_nonneg_of_local_min z y
    (hw'.1.sub (hv.const_smul ε)) (hmin.isLocalMin hnh)
  change 0 ≤ (Δ (w-ε • v)) y at hΔ
  have hsub : (Δ (w-ε • v)) y = (Δ w) y - (Δ (ε • v)) y :=
    hw'.1.laplacian_sub (hv.const_smul ε)
  rw [hsub,InnerProductSpace.laplacian_smul ε hv] at hΔ
  have hh := mul_le_mul_of_nonneg_left
    (annularBarrier_subsolution a A R C y hA hR hC.le hlarge hy.1) hε.le
  change ε*(C*v y) ≤ ε*(Δ v) y at hh
  change 0 ≤ (Δ w) y - ε*(Δ v) y at hΔ
  change w y-ε*v y < 0 at hyz
  have hneg := mul_neg_of_pos_of_neg hC hyz
  nlinarith [hw'.2]

/-- At the outer sphere the inward directional derivative of the actual
    exponential barrier is strictly positive. -/
theorem annularBarrier_inward_fderiv (a : E) (A R : ℝ) (x : E)
    (hx : ‖x-a‖=R) :
    fderiv ℝ (annularBarrier a A R) x (a-x) =
      2*A*R^2*Real.exp (-A*R^2) := by
  unfold annularBarrier
  rw [fderiv_sub_const]
  have h := ((annularArg_smooth a A x).differentiableAt (by norm_num)).hasFDerivAt.exp
  have hh : fderiv ℝ (fun y => Real.exp (annularArg a A y)) x =
      Real.exp (annularArg a A x) • fderiv ℝ (annularArg a A) x := h.fderiv
  rw [hh,annularArg_fderiv]
  change Real.exp (annularArg a A x)*((-2*A)*⟪x-a,a-x⟫_ℝ) = _
  rw [show a-x=-(x-a) by abel, inner_neg_right,real_inner_self_eq_norm_sq,hx]
  simp [annularArg,hx]
  ring

/-- The actual comparison on a tangent ball gives the inward Hopf inequality,
    not merely a value estimate. -/
theorem inward_Hopf_of_annular_compare (a : E) (A R ε : ℝ) (w : E → ℝ) (x : E)
    (hA : 0 < A) (hR : 0 < R) (hε : 0 < ε)
    (hx : ‖x-a‖=R) (hwx : w x=0)
    (hw : DifferentiableAt ℝ w x)
    (hcomp : ∀ y ∈ closedAnnulus a R, ε*annularBarrier a A R y ≤ w y) :
    0 < fderiv ℝ w x (a-x) := by
  let K := closedAnnulus a R
  let v : E → ℝ := annularBarrier a A R
  let z : E → ℝ := w-ε • v
  have hz : z x=0 := by
    change w x-ε*v x=0
    have hvx : v x=0 := annularBarrier_boundary a A R x hx
    rw [hwx,hvx]
    ring
  have hmin : IsMinOn z K x := by
    intro y hy
    rw [hz]
    change 0 ≤ w y-ε*v y
    exact sub_nonneg.mpr (hcomp y hy)
  have ht : a-x ∈ posTangentConeAt K x := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Filter.Eventually.frequently
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t<1/2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [hpos,hsmall] with t hp hs
    have he : x+t • (a-x)-a = (1-t) • (x-a) := by module
    change R/2 ≤ ‖x+t • (a-x)-a‖ ∧ ‖x+t • (a-x)-a‖ ≤ R
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1-t),hx]
    constructor <;> nlinarith
  have hv := (annularBarrier_smooth a A R x).differentiableAt (by norm_num)
  have hdz : HasFDerivAt z (fderiv ℝ w x-ε • fderiv ℝ v x) x :=
    hw.hasFDerivAt.sub (hv.hasFDerivAt.const_smul ε)
  have h := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hdz.hasFDerivWithinAt ht
  change 0 ≤ fderiv ℝ w x (a-x)-ε*fderiv ℝ v x (a-x) at h
  have hval : fderiv ℝ v x (a-x)=2*A*R^2*Real.exp (-A*R^2) :=
    annularBarrier_inward_fderiv a A R x hx
  rw [hval] at h
  have hp : 0 < ε*(2*A*R^2*Real.exp (-A*R^2)) := by positivity
  linarith

/-- Actual tangent-ball Hopf principle for a C² supersolution of Δ-C with
    C>0 and positive open-ball interior, without any structural assumption
    on a nonlinear reaction. -/
theorem inward_Hopf_ball (a : E) (R C : ℝ) (w : E → ℝ) (x : E)
    (hR : 0 < R) (hC : 0 < C) (hx : ‖x-a‖=R) (hwx : w x=0)
    (hw : DifferentiableAt ℝ w x)
    (hc : ContinuousOn w (Metric.closedBall a R))
    (hpos : ∀ y, ‖y-a‖<R → 0 < w y)
    (hnonneg : ∀ y, ‖y-a‖≤R → 0 ≤ w y)
    (hPDE : ∀ y, ‖y-a‖<R → ContDiffAt ℝ 2 w y ∧ (Δ w) y≤C*w y) :
    0 < fderiv ℝ w x (a-x) := by
  let A := (2*(Module.finrank ℝ E : ℝ)+C+1)/R^2+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : 1 ≤ A := by
    dsimp [A]
    have h : 0 ≤ (2*(Module.finrank ℝ E : ℝ)+C+1)/R^2 := by positivity
    linarith
  have hAe : A*R^2 = 2*(Module.finrank ℝ E : ℝ)+C+1+R^2 := by
    dsimp [A]
    field_simp [hR.ne']
  have hlarge : C ≤ A^2*R^2-2*A*(Module.finrank ℝ E : ℝ) := by
    have hh := congrArg (fun z : ℝ => A*z) hAe
    have hAC := mul_le_mul_of_nonneg_right hA1 hC.le
    nlinarith [mul_nonneg hA.le (sq_nonneg R)]
  have hs : IsCompact (Metric.sphere a (R/2)) := isCompact_sphere _ _
  have hsub : Metric.sphere a (R/2) ⊆ Metric.closedBall a R := by
    intro y hy
    rw [Metric.mem_sphere] at hy
    rw [Metric.mem_closedBall,hy]
    linarith
  obtain ⟨ε,hε,hmin⟩ := hs.exists_forall_le (hc.mono hsub) (a:=0) (by
    intro y hy
    apply hpos y
    rw [Metric.mem_sphere,dist_eq_norm] at hy
    rw [hy]
    linarith)
  apply inward_Hopf_of_annular_compare a A R ε w x hA hR hε hx hwx hw
  apply annular_compare a A R C ε w hA hR hC hε hlarge
  · apply hc.mono
    intro y hy
    simpa [Metric.mem_closedBall,dist_eq_norm] using hy.2
  · intro y hy hh
    rcases hh with hh | hh
    · have hsmall : ε ≤ w y := hmin y (by simpa [Metric.mem_sphere,dist_eq_norm] using hh)
      have hB : annularBarrier a A R y ≤ 1 := by
        unfold annularBarrier annularArg
        have h1' : Real.exp (-A*‖y-a‖^2) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          nlinarith [mul_nonneg hA.le (sq_nonneg ‖y-a‖)]
        have h2 := Real.exp_pos (-A*R^2)
        linarith
      exact (mul_le_mul_of_nonneg_left hB hε.le).trans (by simpa using hsmall)
    · rw [annularBarrier_boundary a A R y hh,mul_zero]
      exact hnonneg y hy.2
  · intro y _ hy
    exact hPDE y hy

/-- Strong positivity for the actual multidimensional Laplacian: an open,
    preconnected region supports no nonnegative nontrivial C² solution of
    Δw≤Cw having an interior zero. The proof uses the verified annular
    Hopf estimate and a nearest interior zero. -/
theorem strong_positive (D : Set E) (w : E → ℝ) (C : ℝ)
    (hD : IsOpen D) (hconn : IsPreconnected D) (hC : 0 < C)
    (hnonneg : ∀ x ∈ D, 0 ≤ w x)
    (hPDE : ∀ x ∈ D, ContDiffAt ℝ 2 w x ∧ (Δ w) x ≤ C*w x)
    (hnontrivial : ∃ x ∈ D, 0 < w x) :
    ∀ x ∈ D, 0 < w x := by
  let P := D ∩ {x : E | 0 < w x}
  have hw : ContinuousOn w D := fun x hx => (hPDE x hx).1.continuousAt.continuousWithinAt
  have hP : IsOpen P := (continuousOn_open_iff hD).mp hw (Ioi 0) isOpen_Ioi
  have hPn : (D ∩ P).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := hnontrivial
    exact ⟨x,hx,⟨hx,hx'⟩⟩
  have hcl : closure P ∩ D ⊆ P := by
    intro z hz
    refine ⟨hz.2,?_⟩
    change 0 < w z
    by_contra hn
    have hz0 : w z=0 := le_antisymm (le_of_not_gt hn) (hnonneg z hz.2)
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hD z hz.2
    obtain ⟨a,ha,had⟩ := Metric.mem_closure_iff.mp hz.1 (r/4) (by positivity)
    have hapos : 0 < w a := ha.2
    have hdist : dist z a < r/4 := had
    let B := Metric.closedBall a (r/2)
    have hBD : B ⊆ D := by
      intro y hy
      apply hball
      rw [Metric.mem_ball]
      have hya : dist y a ≤ r/2 := hy
      have hh := dist_triangle y a z
      rw [dist_comm a z] at hh
      linarith
    have hzB : z ∈ B := by
      change dist z a ≤ r/2
      linarith
    let Z := B ∩ w ⁻¹' ({0} : Set ℝ)
    have hZ : IsCompact Z := by
      apply (isCompact_closedBall a (r/2)).of_isClosed_subset
      · exact (hw.mono hBD).preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
      · exact inter_subset_left
    have hZn : Z.Nonempty := ⟨z,hzB,by simpa [hz0]⟩
    obtain ⟨y,hy,hmin⟩ := hZ.exists_isMinOn hZn
      ((continuous_id.dist continuous_const : Continuous (fun x : E => dist x a)).continuousOn)
    let R := dist y a
    have hy0 : w y=0 := hy.2
    have hR : 0 < R := by
      dsimp [R]
      apply dist_pos.mpr
      intro h
      rw [h] at hy0
      linarith
    have hRbound : R ≤ r/2 := hy.1
    have hballD : Metric.closedBall a R ⊆ D := fun q hq => hBD
      (Metric.closedBall_subset_closedBall hRbound hq)
    have hyR : ‖y-a‖=R := by simp [R,dist_eq_norm]
    have hinner : ∀ q, ‖q-a‖<R → 0 < w q := by
      intro q hq
      have hqD := hballD (by simpa [Metric.mem_closedBall,dist_eq_norm] using hq.le : q ∈ Metric.closedBall a R)
      by_contra hqneg
      have hq0 : w q=0 := le_antisymm (le_of_not_gt hqneg) (hnonneg q hqD)
      have hqB : q ∈ B := Metric.closedBall_subset_closedBall hRbound (by simpa [Metric.mem_closedBall,dist_eq_norm] using hq.le)
      have hqZ : q ∈ Z := ⟨hqB,hq0⟩
      have hh := hmin hqZ
      change R ≤ dist q a at hh
      rw [dist_eq_norm] at hh
      linarith
    have hyD := hballD (by simpa [Metric.mem_closedBall,dist_eq_norm,hyR] : y ∈ Metric.closedBall a R)
    have hyDiff := (hPDE y hyD).1.differentiableAt (by norm_num)
    have hhopf := inward_Hopf_ball a R C w y hR hC hyR hy0 hyDiff (hw.mono hballD)
      hinner
      (fun q hq => hnonneg q (hballD (by simpa [Metric.mem_closedBall,dist_eq_norm] using hq)))
      (fun q hq => hPDE q (hballD (by simpa [Metric.mem_closedBall,dist_eq_norm] using hq.le)))
    have hm : IsLocalMin w y := by
      filter_upwards [hD.mem_nhds hyD] with q hq
      rw [hy0]
      exact hnonneg q hq
    have hh := hm.fderiv_eq_zero
    rw [hh] at hhopf
    simp at hhopf
  have hsub := hconn.subset_of_closure_inter_subset hP hPn hcl
  exact fun x hx => (hsub hx).2

end Brezis
