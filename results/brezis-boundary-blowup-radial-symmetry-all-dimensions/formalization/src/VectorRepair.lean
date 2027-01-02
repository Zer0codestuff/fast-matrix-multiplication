import TrimmedDivCurlRepair
import MollifierGradientBound

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral

noncomputable def synthesizeCoordinates (v : OrthonormalBasis ι ℝ (CoordSpace ι))
    (Z : ι→CoordSpace ι→ℝ) (x : CoordSpace ι) : CoordSpace ι :=
  v.repr.symm (WithLp.toLp 2 (fun i=>Z i x))

theorem synthesizeCoordinates_inner (v : OrthonormalBasis ι ℝ (CoordSpace ι))
    (Z : ι→CoordSpace ι→ℝ) (x : CoordSpace ι) (i : ι) :
    ⟪synthesizeCoordinates v Z x,v i⟫_ℝ=Z i x := by
  rw [real_inner_comm,←v.repr_apply_apply]
  simp [synthesizeCoordinates]

theorem synthesizeCoordinates_continuous (v : OrthonormalBasis ι ℝ (CoordSpace ι))
    (Z : ι→CoordSpace ι→ℝ) (hZ : ∀ i,Continuous (Z i)) :
    Continuous (synthesizeCoordinates v Z) :=
  v.repr.symm.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : ι=>ℝ)).comp (continuous_pi hZ))

theorem synthesizeCoordinates_sq_sub (v : OrthonormalBasis ι ℝ (CoordSpace ι))
    (Z H : ι→CoordSpace ι→ℝ) (x : CoordSpace ι) :
    ‖synthesizeCoordinates v Z x-synthesizeCoordinates v H x‖^2=∑ i,(Z i x-H i x)^2 := by
  rw [←OrthonormalBasis.sum_sq_inner_left v]
  simp_rw [inner_sub_left,synthesizeCoordinates_inner]

theorem synthesizeCoordinates_eq (v : OrthonormalBasis ι ℝ (CoordSpace ι))
    (Z : ι→CoordSpace ι→ℝ) (x z : CoordSpace ι)
    (hZ : ∀ i,Z i x=⟪z,v i⟫_ℝ) : synthesizeCoordinates v Z x=z := by
  apply v.repr.injective
  ext i
  rw [v.repr_apply_apply,v.repr_apply_apply,real_inner_comm (synthesizeCoordinates v Z x) (v i),synthesizeCoordinates_inner,hZ,real_inner_comm z]

theorem truncatedVector_error_tail (z m : CoordSpace ι) (c : ℝ) (hc : 0<c)
    (hm : 32*c≤‖m‖) :
    ‖z-truncatedVector c z‖^2 ≤ (if 4*(c/2)/3<‖z-m‖ then ‖z-m‖^2 else 0) := by
  by_cases hh : 2*c≤‖z‖
  · rw [truncatedVector_identity c hc z hh,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
    split <;> positivity
  · have hnorm : ‖z‖<2*c := lt_of_not_ge hh
    have h := norm_add_le (m-z) z
    rw [show (m-z)+z=m by abel,norm_sub_rev m z] at h
    have hzm : 4*(c/2)/3<‖z-m‖ := by linarith
    rw [if_pos hzm]
    have hdiff : ‖z-truncatedVector c z‖≤‖z‖ := by
      unfold truncatedVector
      rw [show z-targetSwitch c (2*c) ‖z‖ • z=(1-targetSwitch c (2*c) ‖z‖) • z by module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (targetSwitch_range _ _ _).2)]
      have hs := (targetSwitch_range c (2*c) ‖z‖).1
      nlinarith [mul_nonneg hs (norm_nonneg z)]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    exact hdiff.trans (by linarith)

theorem physical_pseudo_trunc_error (I : Box ι) (s r c D : ℝ)
    (hrs : r<s) (hw : ∀ i,I.upper i-I.lower i=2*s)
    (hI : Dyadic.IsCube I) (hc : 0<c) (hD : 0≤D)
    (G : CoordSpace ι→CoordSpace ι) (m₀ : CoordSpace ι) (hm : 32*c≤‖m₀‖)
    (hG : Continuous G)
    (B : CoordSpace ι→CoordSpace ι) (hB : B=fun x=>G x-m₀)
    (hpar : (∫ x in coordBoxSet I,‖B x‖)≤
      ((4*(c/2)/3)/(4*(2:ℝ)^(Fintype.card ι)))*Dyadic.mass I)
    (hvar : ∀ J≤I,Dyadic.IsCube J→
      (∫ x in J,‖B (WithLp.toLp 2 x)-Dyadic.boxMean J (fun y=>B (WithLp.toLp 2 y))‖^2)≤D*Dyadic.mass J) :
    (∫ x in closedBall (cubeCenter I) r,‖G x-truncatedVector c (G x)‖^2)≤
      (16/9:ℝ)*D*(((4*(c/2)/3)/(4*(2:ℝ)^(Fintype.card ι)))^2)⁻¹*(∫ x in coordBoxSet I,‖B x‖^2) := by
  let S := closedBall (cubeCenter I) r
  let Q := coordBoxSet I
  let T := {y|4*(c/2)/3<‖B y‖}
  let g := fun x=>‖B x‖^2
  have hcB : Continuous B := by rw [hB]; exact hG.sub continuous_const
  have hTm : MeasurableSet T := measurableSet_lt measurable_const hcB.measurable.norm
  have hGtr : Continuous (fun x=>truncatedVector c (G x)) :=
    ((targetSwitch_contDiff c (2*c)).continuous.comp hG.norm).smul hG
  have hGi : IntegrableOn (fun x=>‖G x-truncatedVector c (G x)‖^2) S volume :=
    ((hG.sub hGtr).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hGI : IntegrableOn g Q volume := coordBoxSet_integrableOn I g (hcB.norm.pow 2)
  have hSQ : S⊆Q := cube_inner_ball I s r hrs hw
  have hIneq := setIntegral_mono_on hGi ((hGI.mono_set hSQ).indicator hTm) measurableSet_closedBall
    (fun x hx=>by
      have hh := truncatedVector_error_tail (G x) m₀ c hc hm
      by_cases ht : x∈T
      · rw [indicator_of_mem ht]
        have ht' : 4*(c/2)/3<‖G x-m₀‖ := by simpa [T,hB] using ht
        rw [if_pos ht'] at hh
        simpa [g,hB] using hh
      · rw [indicator_of_notMem ht]
        have ht' : ¬4*(c/2)/3<‖G x-m₀‖ := by simpa [T,hB] using ht
        rwa [if_neg ht'] at hh)
  rw [integral_indicator hTm,Measure.restrict_restrict hTm,Set.inter_comm T] at hIneq
  have hST : S∩T⊆Q∩T := inter_subset_inter_left T hSQ
  exact hIneq.trans ((setIntegral_mono_set (hGI.mono_set inter_subset_left) (ae_of_all _ (fun x=>sq_nonneg _))
    (Filter.Eventually.of_forall hST)).trans
    (physical_cube_relative_tail I hI B (4*(c/2)/3) D (by positivity) hD hcB hpar hvar))

/-- Reassemble the genuine repaired vector and sum the exact coordinate
    energies, using orthonormal coordinates rather than a surrogate norm. -/
theorem vector_mollifier_repair (m : ℕ) (r L : ℝ)
    (hr : 0<r) (hL : 0≤L) (hm : Module.finrank ℝ (CoordSpace ι)=m+1)
    (v : OrthonormalBasis ι ℝ (CoordSpace ι)) (Z : ι→CoordSpace ι→ℝ)
    (hZ : ∀ j,ContDiff ℝ 1 (Z j)) (hZs : ∀ j,HasCompactSupport (Z j))
    (x₀ : CoordSpace ι)
    (hbase : ∀ j,(∫ x : CoordSpace ι,|fderiv ℝ (RadialKernel.baseRepairPotential (V:=CoordSpace ι) m
      (RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι)))) x (v j)|)≤L) :
    let H := fun i=>scalarConvolution (μ:=volume) (Z i)
      (mollifier (V:=CoordSpace ι) (m+1) (RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι))) (r/8))
    (∫ x in closedBall x₀ (r/8),‖synthesizeCoordinates v Z x-synthesizeCoordinates v H x‖^2)≤
      (Fintype.card ι:ℝ)*8*(r/8)^2*((Fintype.card (Option ι):ℝ)*L^2*(∫ x in closedBall x₀ (r/2),localDivCurlSq v Z x)) := by
  dsimp only
  let H := fun i=>scalarConvolution (μ:=volume) (Z i)
      (mollifier (V:=CoordSpace ι) (m+1) (RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι))) (r/8))
  have hH : ∀ i,Continuous (H i) := fun i=>scalarConvolution_continuous _ _ (hZ i).continuous
    (mollifier_continuous _ _ _) (hZs i) (mollifier_compact _ _ _ (by positivity))
  change (∫ x in closedBall x₀ (r/8),‖synthesizeCoordinates v Z x-synthesizeCoordinates v H x‖^2)≤_
  simp_rw [synthesizeCoordinates_sq_sub]
  have hInt : ∀ i, IntegrableOn (fun x=>(Z i x-H i x)^2) (closedBall x₀ (r/8)) volume := fun i=>
    (((hZ i).continuous.sub (hH i)).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [integral_finsetSum _ (fun i _=>hInt i)]
  calc
    _ ≤ ∑ _ : ι, 8*(r/8)^2*((Fintype.card (Option ι):ℝ)*L^2*(∫ x in closedBall x₀ (r/2),localDivCurlSq v Z x)) :=
      Finset.sum_le_sum (fun i _=>local_trimmed_divcurl_repair m r L hr hL hm v Z hZ hZs x₀ i hbase)
    _ = _ := by simp; ring

end Brezis

