import AngularIntegral

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem unitSphere_norm (y : UnitSphere V) : ‖(y:V)‖=1 := by
  simpa [mem_sphere,dist_zero_right] using y.property

theorem unitSphere_scaled_norm (R : ℝ) (hR : 0≤R) (y : UnitSphere V) : ‖R • (y:V)‖=R := by
  rw [norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_nonneg hR,mul_one]

theorem poissonKernel_joint_continuousOn (R r : ℝ) (hr : r<R) (hR : 0<R)
    (b : UnitSphere V→ℝ) (hb : Continuous b) :
    ContinuousOn (fun p : V×UnitSphere V=>b p.2*poissonKernel R (R • (p.2:V)) p.1)
      (closedBall 0 r ×ˢ univ) := by
  have hc : Continuous (fun p : V×UnitSphere V=>‖p.1-R • (p.2:V)‖^(Module.finrank ℝ V)) :=
    ((continuous_fst.sub (continuous_const.smul (continuous_subtype_val.comp continuous_snd))).norm.pow _)
  have hn : ∀ p : V×UnitSphere V,p∈closedBall 0 r ×ˢ univ→
      ‖p.1-R • (p.2:V)‖^(Module.finrank ℝ V)≠0 := by
    intro p hp
    apply pow_ne_zero
    apply norm_ne_zero_iff.mpr
    intro h
    have he := sub_eq_zero.mp h
    have hp' : ‖p.1‖≤r := by simpa [mem_closedBall,dist_zero_right] using hp.1
    rw [he,unitSphere_scaled_norm R hR.le] at hp'
    linarith
  have hcut : Continuous (ballCutoff (0:V) R) := continuous_iff_continuousAt.mpr
    (fun x=>(ballCutoff_contDiffAt 0 R x).continuousAt)
  unfold poissonKernel inverseRadiusPower
  simp only [zpow_neg,zpow_natCast]
  change ContinuousOn (fun p : V×UnitSphere V=>b p.2*(R^((Module.finrank ℝ V:ℤ)-2)*(ballCutoff (0:V) R p.1*(‖p.1-R • (p.2:V)‖^(Module.finrank ℝ V))⁻¹))) _
  exact (hb.comp continuous_snd).continuousOn.mul
    (continuousOn_const.mul ((hcut.comp continuous_fst).continuousOn.mul (hc.continuousOn.inv₀ hn)))

theorem poissonFiniteSum_harmonic (R r : ℝ) (hr : r<R) (hR : 0<R)
    (I : Finset (UnitSphere V)) (a b : UnitSphere V→ℝ) (x : V)
    (hx : x∈closedBall 0 r) :
    ContDiffAt ℝ 2 (fun z=>∑ i∈I,a i*b i*poissonKernel R (R • (i:V)) z) x ∧
    (Δ (fun z=>∑ i∈I,a i*b i*poissonKernel R (R • (i:V)) z)) x=0 := by
  classical
  have hterm : ∀ i : UnitSphere V,ContDiffAt ℝ 2 ((a i*b i) • poissonKernel R (R • (i:V))) x ∧
      (Δ ((a i*b i) • poissonKernel R (R • (i:V)))) x=0 := by
    intro i
    have hne : x≠R • (i:V) := by
      intro he
      have hh : ‖x‖≤r := by simpa [mem_closedBall,dist_zero_right] using hx
      rw [he,unitSphere_scaled_norm R hR.le] at hh
      linarith
    have h := poissonKernel_C2 R (R • (i:V)) x hne
    refine ⟨?_,?_⟩
    · change ContDiffAt ℝ 2 (fun z=>(a i*b i) • poissonKernel R (R • (i:V)) z) x
      exact h.const_smul _
    ·
      rw [InnerProductSpace.laplacian_smul _ h,poissonKernel_laplacian _ _ _ hne (unitSphere_scaled_norm R hR.le i)]
      simp
  induction I using Finset.induction_on with
  | empty => simp [InnerProductSpace.laplacian_const]; exact contDiffAt_const
  | insert i I hi ih =>
    have he : (fun z=>∑ j∈insert i I,a j*b j*poissonKernel R (R • (j:V)) z)=
        ((a i*b i) • poissonKernel R (R • (i:V)))+(fun z=>∑ j∈I,a j*b j*poissonKernel R (R • (j:V)) z) := by
      funext z
      simp only [Finset.sum_insert hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [he]
    refine ⟨(hterm i).1.add ih.1,?_⟩
    have hh := (hterm i).1.laplacian_add ih.1
    change (Δ (((a i*b i) • poissonKernel R (R • (i:V)))+(fun z=>∑ j∈I,a j*b j*poissonKernel R (R • (j:V)) z))) x=_ at hh
    rw [hh,(hterm i).2,ih.2,add_zero]

/-- Every angular Poisson integral has arbitrarily accurate finite classical
    harmonic approximations on any strictly interior closed ball. -/
theorem poissonIntegral_approx (y₀ : UnitSphere V) (R r : ℝ) (hr : r<R) (hR : 0<R)
    (b : UnitSphere V→ℝ) (hb : Continuous b) (ε : ℝ) (hε : 0<ε) :
    ∃ H : V→ℝ,(∀ x∈closedBall 0 r,ContDiffAt ℝ 2 H x ∧ (Δ H) x=0) ∧
      ∀ x∈closedBall 0 r,|(∫ y,b y*poissonKernel R (R • (y:V)) x ∂(angularProbability y₀))-H x|≤ε := by
  letI : IsProbabilityMeasure (angularProbability y₀) := angularProbability_isProbability y₀
  obtain ⟨I,a,ha,hs,herr⟩ := compact_integral_approx (angularProbability y₀)
    (closedBall (0:V) r) (isCompact_closedBall _ _)
    (fun p : V×UnitSphere V=>b p.2*poissonKernel R (R • (p.2:V)) p.1)
    (poissonKernel_joint_continuousOn R r hr hR b hb) ε hε
  refine ⟨fun z=>∑ i∈I,a i*b i*poissonKernel R (R • (i:V)) z,
    poissonFiniteSum_harmonic R r hr hR I a b,?_⟩
  intro x hx
  have he := herr x hx
  simp only [mul_assoc] at he ⊢
  exact he

end Brezis
