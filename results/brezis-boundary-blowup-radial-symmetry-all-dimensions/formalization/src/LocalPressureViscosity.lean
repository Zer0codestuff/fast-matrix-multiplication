import LocalExtension

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pressure_eventual_congr (u U : V→ℝ) (F : ℝ→ℝ) (v : ι→V) (x₀ : V)
    (he : U =ᶠ[𝓝 x₀] u) : solPressure U F v =ᶠ[𝓝 x₀] solPressure u F v := by
  filter_upwards [he,he.fderiv (𝕜:=ℝ)] with x hx hd
  unfold solPressure pressure speedSq gradientCoordinate
  simp only [Function.comp_apply]
  rw [hx,hd]

/-- At each classical C² point, every locally C² upper test of the
    actual pressure has Laplacian at least the true weak Laplacian.
    This is fully local, not restricted to globally smooth solutions. -/
theorem local_pressure_upper_test (v : OrthonormalBasis ι ℝ V)
    (u φ : V→ℝ) (F f : ℝ→ℝ) (x₀ : V)
    (hu : ContDiffAt ℝ 2 u x₀) (hφ : ContDiffAt ℝ 2 φ x₀)
    (hf : Continuous f) (hF : ∀ t,HasDerivAt F (f t) t)
    (hPDE : ∀ᶠ x in 𝓝 x₀,(Δ u) x=f (u x))
    (hcontact : solPressure u F v x₀=φ x₀)
    (hupper : ∀ᶠ x in 𝓝 x₀,solPressure u F v x≤φ x) :
    2*(Algebra.frob (actualHessian u v x₀)-(f (u x₀))^2)≤(Δ φ) x₀ := by
  obtain ⟨U,hU,hUs,he⟩ := local_C2_compact_extension u x₀ hu
  obtain ⟨Φ,hΦ,hΦs,hΦeq⟩ := local_C2_compact_extension φ x₀ hφ
  let P := solPressure U F v
  let Q := fun x=>2*(Algebra.frob (actualHessian U v x)-(f (U x))^2)
  have hP : ContDiff ℝ 1 P := by
    have hc : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
      ⟨fun t=>(hF t).differentiableAt,by
        have hh : deriv F=f := funext (fun t=>(hF t).deriv)
        rw [hh]; exact hf⟩
    exact contDiff_iff_contDiffAt.mpr (fun x=>solPressure_contDiffAt U F v x hU.contDiffAt hc.contDiffAt)
  have hQ : Continuous Q := by
    have hG : ∀ i,ContDiff ℝ 1 (gradientCoordinate U v i) := fun i=>contDiff_iff_contDiffAt.mpr
      (fun x=>gradientCoordinate_contDiffAt U v i x hU.contDiffAt)
    have hH : ∀ i j,Continuous (fun x=>actualHessian U v x i j) :=
      fun i j=>continuous_directional_deriv _ _ (hG i)
    unfold Q Algebra.frob
    exact continuous_const.mul
      ((continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>(hH i j).pow 2))).sub
        ((hf.comp hU.continuous).pow 2))
  have hPe := pressure_eventual_congr u U F v x₀ he
  have hcont : P x₀=Φ x₀ := by
    change solPressure U F v x₀=Φ x₀
    rw [hPe.self_of_nhds,hcontact,hΦeq.self_of_nhds]
  have hupper' : ∀ᶠ x in 𝓝 x₀,P x≤Φ x := by
    filter_upwards [hPe,hΦeq,hupper] with x hx hy hz
    change solPressure U F v x≤Φ x
    rw [hx,hy]
    exact hz
  have hPDE' : ∀ᶠ x in 𝓝 x₀,(Δ U) x=f (U x) := by
    filter_upwards [he,InnerProductSpace.laplacian_congr_nhds he,hPDE] with x hx hy hz
    rw [hx,hy,hz]
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hPDE'
  let R := r/2
  have hR : 0<R := by dsimp [R]; positivity
  have hweak : ∀ ζ : V→ℝ,ContDiff ℝ 1 ζ→HasCompactSupport ζ→
      tsupport ζ⊆closedBall x₀ R→
      (∫ x,∑ j,fderiv ℝ P x (v j)*fderiv ℝ ζ x (v j) ∂(volume : Measure V))=
        -(∫ x,Q x*ζ x ∂(volume : Measure V)) := by
    intro ζ hζ hζs hts
    have h := weak_pressure_laplacian (μ:=(volume : Measure V)) U ζ F f v hU hUs hζ hζs hf hF (fun x hx=>by
      have hh : dist x x₀≤R := hts hx
      exact hball (hh.trans_lt (by dsimp [R]; linarith)))
    change (∫ x,∑ j,fderiv ℝ (solPressure U F v) x (v j)*fderiv ℝ ζ x (v j))=_
    rw [h]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    unfold Q
    ring
  have hh := weak_laplacian_upper_test (μ:=(volume : Measure V)) v P Q Φ hP hQ hΦ x₀ R hR hcont hupper' hweak
  have hH : actualHessian U v x₀=actualHessian u v x₀ := by
    funext i j
    have hG : gradientCoordinate U v i =ᶠ[𝓝 x₀] gradientCoordinate u v i := by
      filter_upwards [he.fderiv (𝕜:=ℝ)] with x hx
      unfold gradientCoordinate
      rw [hx]
    unfold actualHessian jacobianComponents
    rw [hG.fderiv_eq]
  unfold Q at hh
  rw [he.self_of_nhds,hH,(InnerProductSpace.laplacian_congr_nhds hΦeq).self_of_nhds] at hh
  exact hh

end Brezis
