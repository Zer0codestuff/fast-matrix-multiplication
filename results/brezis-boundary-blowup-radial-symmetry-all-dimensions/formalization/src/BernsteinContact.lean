import BernsteinContactSupport

open Filter Set MeasureTheory Measure Metric Finset
set_option maxHeartbeats 300000
set_option diagnostics true
attribute [local irreducible] Module.finrank Laplacian.laplacian stdOrthonormalBasis Mul.mul HMul.hMul Div.div HDiv.hDiv HPow.hPow Pow.pow Add.add HAdd.hAdd
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- At a positive pressure contact with the actual logarithmic Bernstein
    upper test, the fully normalized scalar inequality bounds the local
    gradient. The PDE is only assumed near the contact point. -/
theorem actual_bernstein_contact (u η : V→ℝ) (F f : ℝ→ℝ) (x : V)
    (a c : ℝ) (hu : ContDiffAt ℝ 2 u x) (hη : ContDiffAt ℝ 2 η x)
    (hf : Continuous f) (hF : ∀ t,HasDerivAt F (f t) t)
    (hPDE : ∀ᶠ y in 𝓝 x,(Δ u) y=f (u y))
    (hfn : 0≤f (u x)) (hFn : 0≤F (u x))
    (hv : 0<u x-a) (he : 0<η x)
    (hP : 0<solPressure u F (stdOrthonormalBasis ℝ V) x)
    (hcontact : solPressure u F (stdOrthonormalBasis ℝ V) x=
      bernsteinTest (fun y=>u y-a) η c x)
    (hupper : ∀ᶠ y in 𝓝 x,solPressure u F (stdOrthonormalBasis ℝ V) y≤
      bernsteinTest (fun y=>u y-a) η c y) :
    gradientSquare u x*(η x)^2≤
      (u x-a)^2*(256*gradientSquare η x+16*|η x*(Δ η) x|) := by
  let v := stdOrthonormalBasis ℝ V
  let U := gradientCoordinate u v
  let q := speed U x
  let n := fun i=>unitDirection U i x
  let g := fun i=>fderiv ℝ η x (v i)
  let Y := Real.sqrt (gradientSquare η x)
  let P := solPressure u F v
  let e := η x
  let V0 := u x-a
  let X := q*e/V0
  let L := bernsteinLog (fun y=>u y-a) η c
  let Φ := bernsteinTest (fun y=>u y-a) η c
  have hc : P x=Φ x := hcontact
  let ell := fun i=>fderiv ℝ L x (v i)
  have hvc : ContDiffAt ℝ 2 (fun y=>u y-a) x := hu.sub contDiffAt_const
  have hL : ContDiffAt ℝ 2 L x := bernsteinLog_contDiffAt _ η c x hvc hη hv he
  have hΦ : ContDiffAt ℝ 2 Φ x := Real.contDiff_exp.contDiffAt.comp x hL
  have hP0 : P x≤speedSq U x := by
    change speedSq U x-2*F (u x)≤speedSq U x
    linarith
  have hq : 0<q := Real.sqrt_pos.mpr (hP.trans_le hP0)
  have hq2 : q^2=gradientSquare u x := speed_sq U x
  have hG : 0≤gradientSquare η x := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hvder : ∀ b : V,fderiv ℝ (fun y=>u y-a) x b=fderiv ℝ u x b := by
    intro b
    have hh := ((hu.differentiableAt (by norm_num)).hasFDerivAt.sub (hasFDerivAt_const a x)).fderiv
    rw [show fderiv ℝ (fun y=>u y-a) x=fderiv ℝ u x-0 from hh,sub_zero]
  have hvgrad : gradientSquare (fun y=>u y-a) x=q^2 := by
    unfold gradientSquare
    simp_rw [hvder]
    rw [hq2]
    rfl
  have hvΔ : (Δ (fun y=>u y-a)) x=f (u x) := by
    have hh := hu.laplacian_sub (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : V=>a) x)
    change (Δ (fun y=>u y-a)) x=(Δ u) x-(Δ (fun _ : V=>a)) x at hh
    rw [hh,InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero,hPDE.self_of_nhds]
  have hnormData := bernstein_log_normalization u η x a c hu hη hv he hq
  change Algebra.dot n g≤Y ∧ e^2*gradientSquare L x≤X^2/8+8*Y^2 ∧
    e*Algebra.dot n ell=X/4-2*Algebra.dot n g at hnormData
  obtain ⟨hnY,hAs,hdot⟩ := hnormData
  have hh := pressure_exponential_contact_lower u L F f x hu hL hf hF hPDE hq hcontact hupper
  change (P x)^2*gradientSquare L x/(2*q^2)+(2*f (u x)/q)*(P x*Algebra.dot n ell)≤(Δ Φ) x at hh
  have hΔΦ := bernsteinTest_laplacian (fun y=>u y-a) η c x hvc hη hv he
  change (Δ Φ) x=Φ x*(gradientSquare L x+(Δ (fun y=>u y-a)) x/(4*V0)-
    gradientSquare (fun y=>u y-a) x/(4*V0^2)-2*(Δ η) x/e+2*gradientSquare η x/e^2) at hΔΦ
  have hΔΦ' : (Δ Φ) x=P x*(gradientSquare L x+f (u x)/(4*V0)-
    q^2/(4*V0^2)-2*(Δ η) x/e+2*gradientSquare η x/e^2) := by
    calc
      _ = _ := hΔΦ
      _ = _ := by
        have h1 := congrArg (fun z=>z*(gradientSquare L x+
          (Δ (fun y=>u y-a)) x/(4*V0)-gradientSquare (fun y=>u y-a) x/(4*V0^2)-
          2*(Δ η) x/e+2*gradientSquare η x/e^2)) hc.symm
        exact h1.trans (congrArg (fun z=>P x*z)
          (congrArg₂ (fun d s=>gradientSquare L x+d/(4*V0)-s/(4*V0^2)-
            2*(Δ η) x/e+2*gradientSquare η x/e^2) hvΔ hvgrad))
  have hh' := hh.trans_eq hΔΦ'
  have hGL : 0≤gradientSquare L x := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hGY : gradientSquare η x=Y^2 := (Real.sq_sqrt hG).symm
  have hr := finish_contact_bound (P x) q e V0 (f (u x)) ((Δ η) x) (gradientSquare η x)
    (gradientSquare L x) (Algebra.dot n ell) (Algebra.dot n g) Y
    hP hq he hv hfn hGL (Real.sqrt_nonneg _) hGY hnY hAs hdot hh'
  exact (congrArg (fun z=>z*e^2) hq2.symm).le.trans hr

end Brezis
