import BernsteinTest

open Filter Set MeasureTheory Measure Metric Finset
set_option maxHeartbeats 400000
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem normalized_contact_rearrangement
    (P q e v f D G L N : ℝ)
    (hP : 0<P) (hq : 0<q) (he : 0<e) (hv : 0<v)
    (h : P^2*L/(2*q^2)+(2*f/q)*(P*N)≤
      P*(L+f/(4*v)-q^2/(4*v^2)-2*D/e+2*G/e^2)) :
    (P/(2*q^2)-1)*(e^2*L)+(f*e/q)*(2*e*N-q*e/(4*v))+
      (q*e/v)^2/4+2*(e*D)-2*G≤0 := by
  have hh := mul_le_mul_of_nonneg_left h (show 0≤e^2/P by positivity)
  have heq : (e^2/P)*(P^2*L/(2*q^2)+(2*f/q)*(P*N))-
      (e^2/P)*(P*(L+f/(4*v)-q^2/(4*v^2)-2*D/e+2*G/e^2))=
      (P/(2*q^2)-1)*(e^2*L)+(f*e/q)*(2*e*N-q*e/(4*v))+
      (q*e/v)^2/4+2*(e*D)-2*G := by
    field_simp [hP.ne',hq.ne',he.ne',hv.ne']
    <;> ring
  linarith

theorem finish_contact_bound (P q e v f D G L N d Y : ℝ)
    (hP : 0<P) (hq : 0<q) (he : 0<e) (hv : 0<v) (hf : 0≤f)
    (hL : 0≤L) (hY : 0≤Y) (hGY : G=Y^2) (hd : d≤Y)
    (hA : e^2*L≤(q*e/v)^2/8+8*Y^2) (hN : e*N=q*e/v/4-2*d)
    (h : P^2*L/(2*q^2)+(2*f/q)*(P*N)≤
      P*(L+f/(4*v)-q^2/(4*v^2)-2*D/e+2*G/e^2)) :
    q^2*e^2≤v^2*(256*G+16*|e*D|) := by
  let X := q*e/v
  have hh := normalized_contact_rearrangement P q e v f D G L N hP hq he hv h
  have heq : 2*e*N-q*e/(4*v)=X/4-4*d := by
    calc
      _ = 2*(e*N)-X/4 := by unfold X; ring
      _ = _ := by rw [hN]; unfold X; ring
  rw [heq,hGY] at hh
  have hr := bernstein_normalized_scalar X Y (e*D) (e^2*L) (f*e/q) d (P/(2*q^2))
    (by dsimp [X]; positivity) hY (mul_nonneg (sq_nonneg _) hL) (by positivity) (by positivity) hd hA hh
  rw [←hGY] at hr
  unfold X at hr
  rw [div_pow] at hr
  have hfinal := (div_le_iff₀ (sq_pos_of_pos hv)).mp hr
  rw [mul_pow] at hfinal
  exact hfinal.trans_eq (mul_comm _ _)

theorem pressure_exponential_contact_lower (u L : V→ℝ) (F f : ℝ→ℝ) (x : V)
    (hu : ContDiffAt ℝ 2 u x) (hL : ContDiffAt ℝ 2 L x)
    (hf : Continuous f) (hF : ∀ t,HasDerivAt F (f t) t)
    (hPDE : ∀ᶠ y in 𝓝 x,(Δ u) y=f (u y))
    (hq : 0<speed (gradientCoordinate u (stdOrthonormalBasis ℝ V)) x)
    (hcontact : solPressure u F (stdOrthonormalBasis ℝ V) x=Real.exp (L x))
    (hupper : ∀ᶠ y in 𝓝 x,solPressure u F (stdOrthonormalBasis ℝ V) y≤Real.exp (L y)) :
    let v := stdOrthonormalBasis ℝ V
    let U := gradientCoordinate u v
    let q := speed U x
    let n := fun i=>unitDirection U i x
    let ell := fun i=>fderiv ℝ L x (v i)
    let P := solPressure u F v
    (P x)^2*gradientSquare L x/(2*q^2)+(2*f (u x)/q)*(P x*Algebra.dot n ell)≤
      (Δ (Real.exp ∘ L)) x := by
  dsimp only
  let v := stdOrthonormalBasis ℝ V
  let U := gradientCoordinate u v
  let q := speed U x
  let n := fun i=>unitDirection U i x
  let ell := fun i=>fderiv ℝ L x (v i)
  let P := solPressure u F v
  let Φ := Real.exp ∘ L
  have hc : P x=Φ x := hcontact
  have hΦ : ContDiffAt ℝ 2 Φ x := Real.contDiff_exp.contDiffAt.comp x hL
  have hPc : ContDiffAt ℝ 1 P x := by
    have hc : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
      ⟨fun t=>(hF t).differentiableAt,by have hh : deriv F=f := funext (fun t=>(hF t).deriv); rw [hh]; exact hf⟩
    exact solPressure_contDiffAt u F v x hu hc.contDiffAt
  have hmax : IsLocalMax (P-Φ) x := by
    show ∀ᶠ y in 𝓝 x,(P-Φ) y≤(P-Φ) x
    filter_upwards [hupper] with y hy
    change P y-Φ y≤P x-Φ x
    change P x=Φ x at hcontact
    change P y≤Φ y at hy
    rw [hcontact,sub_self]
    linarith
  have hder : fderiv ℝ P x=fderiv ℝ Φ x := by
    have hh := hmax.fderiv_eq_zero
    rw [((hPc.differentiableAt (by norm_num)).hasFDerivAt.sub
      (hΦ.differentiableAt (by norm_num)).hasFDerivAt).fderiv] at hh
    exact sub_eq_zero.mp hh
  have hPe : ∀ i,fderiv ℝ P x (v i)=P x*ell i := by
    intro i
    rw [hder]
    have hh := fderiv_exp_composition L x (v i) (hL.differentiableAt (by norm_num))
    change fderiv ℝ Φ x (v i)=Φ x*ell i at hh
    rw [hh,←hc]
  have hPsq : Algebra.sq (fun i=>fderiv ℝ P x (v i))=(P x)^2*gradientSquare L x := by
    unfold Algebra.sq Algebra.dot gradientSquare
    simp_rw [hPe]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hPdot : Algebra.dot n (fun i=>fderiv ℝ P x (v i))=P x*Algebra.dot n ell := by
    unfold Algebra.dot
    simp_rw [hPe]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hlow := actual_pressure_differential_lower v u F x (f (u x)) hu (hF _) hq
  change Algebra.sq (fun i=>fderiv ℝ P x (v i))/(2*q^2)+(2*f (u x)/q)*
    Algebra.dot n (fun i=>fderiv ℝ P x (v i))≤_ at hlow
  rw [hPsq,hPdot] at hlow
  have happ := local_pressure_upper_test v u Φ F f x hu hΦ hf hF hPDE hcontact hupper
  exact hlow.trans happ

theorem bernstein_log_normalization (u η : V→ℝ) (x : V) (a c : ℝ)
    (hu : ContDiffAt ℝ 2 u x) (hη : ContDiffAt ℝ 2 η x)
    (hv : 0<u x-a) (he : 0<η x)
    (hq : 0<speed (gradientCoordinate u (stdOrthonormalBasis ℝ V)) x) :
    let v := stdOrthonormalBasis ℝ V
    let U := gradientCoordinate u v
    let q := speed U x
    let n := fun i=>unitDirection U i x
    let g := fun i=>fderiv ℝ η x (v i)
    let Y := Real.sqrt (gradientSquare η x)
    let e := η x
    let V0 := u x-a
    let X := q*e/V0
    let L := bernsteinLog (fun y=>u y-a) η c
    let ell := fun i=>fderiv ℝ L x (v i)
    Algebra.dot n g≤Y ∧ e^2*gradientSquare L x≤X^2/8+8*Y^2 ∧
      e*Algebra.dot n ell=X/4-2*Algebra.dot n g := by
  dsimp only
  let v := stdOrthonormalBasis ℝ V
  let U := gradientCoordinate u v
  let q := speed U x
  let n := fun i=>unitDirection U i x
  let g := fun i=>fderiv ℝ η x (v i)
  let Y := Real.sqrt (gradientSquare η x)
  let e := η x
  let V0 := u x-a
  let X := q*e/V0
  let L := bernsteinLog (fun y=>u y-a) η c
  let ell := fun i=>fderiv ℝ L x (v i)
  let W := fun i=>e*ell i
  have hvc : ContDiffAt ℝ 2 (fun y=>u y-a) x := hu.sub contDiffAt_const
  have hn : Algebra.sq n=1 := direction_unit U x hq
  have hG : 0≤gradientSquare η x := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hg : Algebra.sq g=Y^2 := by
    rw [Real.sq_sqrt hG]
    simp [Algebra.sq,Algebra.dot,gradientSquare,g,v,pow_two]
  have hnY : Algebra.dot n g≤Y := unit_dot_le_sqrt n g Y hn (Real.sqrt_nonneg _) hg
  have hUeq : ∀ i,U i x=q*n i := by
    intro i
    unfold n unitDirection
    change U i x=q*(U i x/q)
    field_simp [show q≠0 from hq.ne']
  have hvder : ∀ b : V,fderiv ℝ (fun y=>u y-a) x b=fderiv ℝ u x b := by
    intro b
    have hh := ((hu.differentiableAt (by norm_num)).hasFDerivAt.sub (hasFDerivAt_const a x)).fderiv
    rw [show fderiv ℝ (fun y=>u y-a) x=fderiv ℝ u x-0 from hh,sub_zero]
  have hW : W=fun i=>X/4*n i-2*g i := by
    funext i
    unfold W ell L
    rw [bernsteinLog_directional _ η c x (v i) hvc hη hv he,hvder]
    change e*(U i x/(4*V0)-2*g i/e)=X/4*n i-2*g i
    rw [hUeq]
    unfold X
    field_simp [show e≠0 from he.ne',show V0≠0 from hv.ne']
    <;> ring
  have hWsq : Algebra.sq W=e^2*gradientSquare L x := by
    unfold Algebra.sq Algebra.dot W ell gradientSquare
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hWdot : Algebra.dot n W=e*Algebra.dot n ell := by
    unfold Algebra.dot W
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hAs : e^2*gradientSquare L x≤X^2/8+8*Y^2 := by
    rw [←hWsq,hW]
    exact bernstein_scaled_log_square n g X Y hn hg
  have hdot : e*Algebra.dot n ell=X/4-2*Algebra.dot n g := by
    rw [←hWdot,hW]
    exact bernstein_scaled_log_dot n g X hn
  exact ⟨hnY,hAs,hdot⟩


end Brezis
