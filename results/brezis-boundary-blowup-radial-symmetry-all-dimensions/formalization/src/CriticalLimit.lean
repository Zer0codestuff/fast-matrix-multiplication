import SmallPrimitiveLimit

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem affine_directional (W : V→L[ℝ] ℝ) (x₀ y b : V) :
    fderiv ℝ (fun x=>W (x-x₀)) y b=W b := by
  have hh := W.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
  have hh' : HasFDerivAt (fun x=>W (x-x₀)) W y := by simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using hh
  rw [hh'.fderiv]

theorem affine_laplacian_zero (W : V→L[ℝ] ℝ) (x₀ y : V) :
    (Δ (fun x=>W (x-x₀))) y=0 := by
  let Vb := stdOrthonormalBasis ℝ V
  have hC : ContDiff ℝ 2 (fun x=>W (x-x₀)) := W.contDiff.comp (contDiff_id.sub contDiff_const)
  have he : ∀ i,gradientCoordinate (fun x=>W (x-x₀)) Vb i=fun _=>W (Vb i) := by
    intro i
    funext x
    exact affine_directional W x₀ x (Vb i)
  rw [←actualHessian_trace (fun x=>W (x-x₀)) Vb y hC.contDiffAt]
  change (∑ i,fderiv ℝ (gradientCoordinate (fun x=>W (x-x₀)) Vb i) y (Vb i))=0
  apply Finset.sum_eq_zero
  intro i hi
  rw [he i,(hasFDerivAt_const (W (Vb i)) y).fderiv]
  rfl

theorem critical_directional_zero (φ : V→ℝ) (x : V)
    (h : gradientSquare φ x=0) (i : Fin (Module.finrank ℝ V)) :
    fderiv ℝ φ x (stdOrthonormalBasis ℝ V i)=0 := by
  have hh : (fderiv ℝ φ x (stdOrthonormalBasis ℝ V i))^2≤gradientSquare φ x := by
    unfold gradientSquare
    exact Finset.single_le_sum (f:=fun j=>(fderiv ℝ φ x (stdOrthonormalBasis ℝ V j))^2) (fun j _=>sq_nonneg _) (mem_univ i)
  rw [h] at hh
  nlinarith [sq_nonneg (fderiv ℝ φ x (stdOrthonormalBasis ℝ V i))]

/-- Every critical-gradient lower test is removable by a tiny affine
    tilt. The direction is the positive diagonal Hessian direction;
    its derivative functional is used for the tilt, so no eigenvector
    theorem or quadratic Taylor approximation is needed. -/
theorem critical_lower_test_removable (u φ : V→ℝ)
    (x₀ : V) (R₀ : ℝ) (hR₀ : 0<R₀) (hu : ContinuousOn u (closedBall x₀ R₀))
    (hφ : ContDiff ℝ 2 φ)
    (hmin : IsLocalMin (u-φ) x₀)
    (hNoncritical : ∀ (ψ : V→ℝ) (x : V),x∈ball x₀ R₀→ContDiff ℝ 2 ψ→
      IsLocalMin (u-ψ) x→0<gradientSquare ψ x→(Δ ψ) x≤0) :
    (Δ φ) x₀≤0 := by
  by_cases hn : 0<gradientSquare φ x₀
  · exact hNoncritical φ x₀ (by simp [mem_ball,hR₀]) hφ hmin hn
  by_contra ht
  have hp : 0<(Δ φ) x₀ := lt_of_not_ge ht
  have hzero : gradientSquare φ x₀=0 := le_antisymm (le_of_not_gt hn)
    (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  let N := (Module.finrank ℝ V:ℝ)
  let a := (Δ φ) x₀/(4*(N+1))
  have hN : 0≤N := by dsimp [N]; positivity
  have ha : 0<a := by dsimp [a]; positivity
  let ψ := fun x=>φ x+annularArg x₀ a x
  have hψ : ContDiff ℝ 2 ψ := contDiff_iff_contDiffAt.mpr
    (fun x=>hφ.contDiffAt.add (annularArg_smooth x₀ a x))
  have hψ0 : ψ x₀=φ x₀ := by simp [ψ,annularArg]
  have hψΔ : ∀ x,(Δ ψ) x=(Δ φ) x-2*a*N := by
    intro x
    have hh := hφ.contDiffAt (x:=x) |>.laplacian_add (annularArg_smooth x₀ a x)
    change (Δ ψ) x=(Δ φ) x+(Δ (annularArg x₀ a)) x at hh
    rw [hh,annularArg_laplacian]
    dsimp [N]; ring
  have hψΔ0 : 0<(Δ ψ) x₀ := by
    rw [hψΔ]
    have hh : 2*a*N<(Δ φ) x₀ := by
      unfold a
      calc
        _ = (2*(Δ φ) x₀*N)/(4*(N+1)) := by ring
        _ < _ := (div_lt_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hp.le hN])
    linarith
  have hψG : gradientSquare ψ x₀=0 := by
    have hh := ((hφ.differentiable (by norm_num) x₀).hasFDerivAt.add
      ((annularArg_smooth x₀ a x₀).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [annularArg_fderiv] at hh
    have hz : fderiv ℝ ψ x₀=fderiv ℝ φ x₀ := by
      rw [show fderiv ℝ ψ x₀=fderiv ℝ φ x₀+(-2*a) • innerSL ℝ (x₀-x₀) from hh]
      simp
    unfold gradientSquare at hzero ⊢
    rw [hz]
    exact hzero
  let v := stdOrthonormalBasis ℝ V
  have htr : 0<∑ i,actualHessian ψ v x₀ i i := by
    change 0<Algebra.tr (actualHessian ψ v x₀)
    rw [actualHessian_trace ψ v x₀ hψ.contDiffAt]
    exact hψΔ0
  obtain ⟨i,hi⟩ : ∃ i,0<actualHessian ψ v x₀ i i := by
    by_contra hn
    push_neg at hn
    exact (not_lt_of_ge (Finset.sum_nonpos (fun i _=>hn i))) htr
  let e := v i
  let D := fun y=>fderiv ℝ ψ y e
  let W := fderiv ℝ D x₀
  have hW : 0<W e := hi
  have hD0 : D x₀=0 := critical_directional_zero ψ x₀ hψG i
  have hDc : ContDiff ℝ 1 D := directional_deriv_C1 ψ hψ e
  have hDF := (hDc.differentiable (by norm_num) x₀).hasFDerivAt
  let b := a*W e/(2*(‖W‖+1))
  have hb : 0<b := by dsimp [b]; positivity
  have hlo := hDF.isLittleO.def hb
  have hlocal : ∀ᶠ x in 𝓝 x₀,
      (u-φ) x₀≤(u-φ) x ∧ 0<(Δ ψ) x ∧
        |D x-W (x-x₀)|≤b*‖x-x₀‖ := by
    have hΔ := (classical_laplacian_continuous v ψ hψ).continuousAt.eventually (Ioi_mem_nhds hψΔ0)
    have hL : ∀ᶠ x in 𝓝 x₀,|D x-W (x-x₀)|≤b*‖x-x₀‖ := by
      filter_upwards [hlo] with x hx
      change ‖D x-D x₀-W (x-x₀)‖≤b*‖x-x₀‖ at hx
      simpa [Real.norm_eq_abs,hD0] using hx
    exact hmin.and (hΔ.and hL)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  let R := min (r/2) (R₀/2)
  have hR : 0<R := lt_min (by positivity) (by positivity)
  have hRR : R<R₀ := (min_le_right _ _).trans_lt (by linarith)
  have hlocalR : ∀ x∈closedBall x₀ R,
      (u-φ) x₀≤(u-φ) x ∧ 0<(Δ ψ) x ∧ |D x-W (x-x₀)|≤b*‖x-x₀‖ := by
    intro x hx
    apply hball
    have hh : dist x x₀≤R := hx
    exact hh.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  let t := a*R/(2*(‖W‖+1))
  have ht0 : 0<t := by dsimp [t]; positivity
  have hts : t*‖W‖<a*R := by
    unfold t
    calc
      _ = a*R*‖W‖/(2*(‖W‖+1)) := by ring
      _ < _ := (div_lt_iff₀ (by positivity)).mpr (by nlinarith [mul_pos ha hR,mul_nonneg (mul_nonneg ha.le hR.le) (norm_nonneg W)])
  let T := fun y=>t*W (y-x₀)
  let ψt := fun y=>ψ y+T y
  have hTc : ContDiff ℝ 2 T := contDiff_const.mul (W.contDiff.comp (contDiff_id.sub contDiff_const))
  have hψt : ContDiff ℝ 2 ψt := hψ.add hTc
  have hψt0 : ψt x₀=φ x₀ := by simp [ψt,T,hψ0]
  have hsub : closedBall x₀ R⊆closedBall x₀ R₀ := closedBall_subset_closedBall hRR.le
  obtain ⟨z,hz,hzmin⟩ := (isCompact_closedBall x₀ R).exists_isMinOn
    ⟨x₀,by simp [mem_closedBall,hR.le]⟩ ((hu.mono hsub).sub hψt.continuous.continuousOn)
  have hzmin0 := hzmin (show x₀∈closedBall x₀ R by simp [mem_closedBall,hR.le])
  have hcompare : a*‖z-x₀‖^2≤t*W (z-x₀) := by
    change u z-ψt z≤u x₀-ψt x₀ at hzmin0
    rw [hψt0] at hzmin0
    have hlow := (hlocalR z hz).1
    change u x₀-φ x₀≤u z-φ z at hlow
    dsimp [ψt,ψ,annularArg,T] at hzmin0
    linarith
  have hWz : 0≤W (z-x₀) := nonneg_of_mul_nonneg_right
    ((mul_nonneg ha.le (sq_nonneg _)).trans hcompare) ht0
  have hdist : ‖z-x₀‖≤t*‖W‖/a := by
    by_cases hz0 : ‖z-x₀‖=0
    · rw [hz0]; positivity
    have hzpos : 0<‖z-x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
    have hh : W (z-x₀)≤‖W‖*‖z-x₀‖ :=
      (le_abs_self _).trans (W.le_opNorm _)
    have h := hcompare.trans (mul_le_mul_of_nonneg_left hh ht0.le)
    apply (le_div_iff₀ ha).mpr
    apply le_of_mul_le_mul_right ?_ hzpos
    nlinarith
  have hzin : z∈ball x₀ R := by
    rw [mem_ball,dist_eq_norm]
    exact hdist.trans_lt ((div_lt_iff₀ ha).mpr (by rwa [mul_comm R a]))
  have hzin0 : z∈ball x₀ R₀ := ball_subset_ball hRR.le hzin
  have hlocmin : IsLocalMin (u-ψt) z := by
    show ∀ᶠ y in 𝓝 z,(u-ψt) z≤(u-ψt) y
    filter_upwards [closedBall_mem_nhds_of_mem hzin] with y hy
    exact hzmin hy
  have hTΔ : (Δ T) z=0 := by
    change (Δ (t • fun y=>W (y-x₀))) z=0
    have hc : ContDiffAt ℝ 2 (fun y=>W (y-x₀)) z := (W.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    rw [InnerProductSpace.laplacian_smul t hc,affine_laplacian_zero,smul_zero]
  have hψtΔ : (Δ ψt) z=(Δ ψ) z := by
    have hh := hψ.contDiffAt (x:=z) |>.laplacian_add hTc.contDiffAt
    change (Δ ψt) z=(Δ ψ) z+(Δ T) z at hh
    rw [hh,hTΔ,add_zero]
  have hder : fderiv ℝ ψt z e=D z+t*W e := by
    have hh := ((hψ.differentiable (by norm_num) z).hasFDerivAt.add
      ((hTc.differentiable (by norm_num) z).hasFDerivAt)).fderiv
    change fderiv ℝ ψt z=fderiv ℝ ψ z+fderiv ℝ T z at hh
    rw [hh]
    have hlin : HasFDerivAt (fun y=>W (y-x₀)) W z := by
      simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using W.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)
    have hTd : HasFDerivAt T (t • W) z := hlin.const_smul t
    change D z+fderiv ℝ T z e=_
    rw [hTd.fderiv]
    rfl
  have hbsmall : b*(t*‖W‖/a)≤t*W e/2 := by
    unfold b
    have hden : 0<2*(‖W‖+1) := by positivity
    calc
      _ = (t*W e*‖W‖)/(2*(‖W‖+1)) := by field_simp [ha.ne'] <;> ring
      _ ≤ _ := (div_le_iff₀ hden).mpr (by nlinarith [mul_nonneg ht0.le hW.le])
  have hDlow : -(b*‖z-x₀‖)≤D z-W (z-x₀) := (abs_le.mp (hlocalR z hz).2.2).1
  have herr := (mul_le_mul_of_nonneg_left hdist hb.le).trans hbsmall
  have hderpos : 0<fderiv ℝ ψt z e := by
    rw [hder]
    linarith [mul_pos ht0 hW]
  have hψtG : 0<gradientSquare ψt z := by
    have hterm : (fderiv ℝ ψt z e)^2≤gradientSquare ψt z := by
      unfold gradientSquare
      exact Finset.single_le_sum (f:=fun j=>(fderiv ℝ ψt z (stdOrthonormalBasis ℝ V j))^2)
        (fun j _=>sq_nonneg _) (mem_univ i)
    exact (sq_pos_of_pos hderpos).trans_le hterm
  have hcontr := hNoncritical ψt z hzin0 hψt hlocmin hψtG
  rw [hψtΔ] at hcontr
  exact (not_lt_of_ge hcontr) (hlocalR z hz).2.1

end Brezis
