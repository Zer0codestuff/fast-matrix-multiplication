import CubeParameters

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral

theorem actual_cutoff_extension (u : CoordSpace ι→ℝ) (F : ℝ→ℝ)
    (v : OrthonormalBasis ι ℝ (CoordSpace ι)) (x₀ : CoordSpace ι) (s c : ℝ)
    (hs : 0<s) (hc : 0<c) (hF : ContDiff ℝ 1 F)
    (hu : ∀ x∈closedBall x₀ (3*s),ContDiffAt ℝ 2 u x ∧ 0≤F (u x)) :
    ∃ Z : ι→CoordSpace ι→ℝ,(∀ i,ContDiff ℝ 1 (Z i)) ∧ (∀ i,HasCompactSupport (Z i)) ∧
      ∀ x∈closedBall x₀ (s/2),∀ i,Z i=ᶠ[𝓝 x] truncatedPseudoGradient c u F v i := by
  let Z := fun i x=>ballTrim (2*s) x₀ x*truncatedPseudoGradient c u F v i x
  refine ⟨Z,?_,?_,?_⟩
  · intro i
    exact ballTrim_mul_C1 (2*s) (3*s) (by positivity) (by linarith) x₀ _
      (fun x hx=>truncatedPseudoGradient_contDiffAt c u F v x i hc (hu x hx).1 hF.contDiffAt (hu x hx).2)
  · intro i
    exact ballTrim_mul_compact (2*s) (by positivity) x₀ _
  · intro x hx i
    have hh : ‖x-x₀‖≤s/2 := by simpa [mem_closedBall,dist_eq_norm] using hx
    exact ballTrim_mul_eq_near (2*s) (by positivity) x₀ x _ (by linarith)

theorem physical_repair_base_const (m : ℕ) (v : OrthonormalBasis ι ℝ (CoordSpace ι)) :
    ∃ L : ℝ,0≤L ∧ ∀ j,
      (∫ x : CoordSpace ι,|fderiv ℝ (RadialKernel.baseRepairPotential (V:=CoordSpace ι) m
      (RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι)))) x (v j)|)≤L := by
  let b := RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι))
  let A := fun j=>∫ x : CoordSpace ι,|fderiv ℝ (RadialKernel.baseRepairPotential (V:=CoordSpace ι) m b) x (v j)|
  have hA : ∀ j,0≤A j := fun j=>integral_nonneg (fun _=>abs_nonneg _)
  exact ⟨∑ j,A j,Finset.sum_nonneg (fun j _=>hA j),fun j=>
    Finset.single_le_sum (fun j _=>hA j) (mem_univ j)⟩

/-- All auxiliary compact cutoff fields and all constants are now
    constructed, not assumed. The only analytic inputs are the actual PDE
    and small primitive, the actual continuous pseudo-gradient extension
    on a local ball, and quadratic oscillation on all subcubes. -/
theorem uniform_actual_cube_step (c : ℝ) (hc : 0<c) :
    ∃ (θ δ : ℝ) (hθ : 0<θ),θ<1 ∧ 0<δ ∧
      ∀ (u : CoordSpace ι→ℝ) (F f : ℝ→ℝ) (ε D : ℝ),0≤ε→ε≤δ→0≤D→D≤δ→
      ∀ (x₀ : CoordSpace ι) (s : ℝ) (hs : 0<s),
      (∀ x∈closedBall x₀ (3*s),ContDiffAt ℝ 2 u x ∧ (Δ u) x=f (u x) ∧
        0≤F (u x) ∧ F (u x)≤ε)→
      ContDiff ℝ 1 F→(∀ t,HasDerivAt F (f t) t)→
      ∀ (G : CoordSpace ι→CoordSpace ι),Continuous G→
      (∀ x∈closedBall x₀ (s/2),G x=pseudoVector u F x)→
      let I := centeredCube x₀ s hs
      let J := centeredCube x₀ (θ*s) (mul_pos hθ hs)
      (∀ J'≤I,Dyadic.IsCube J'→
        (∫ x in J',‖G (WithLp.toLp 2 x)-Dyadic.boxMean J' (fun y=>G (WithLp.toLp 2 y))‖^2)≤D*Dyadic.mass J')→
      32*c≤‖physicalCubeMean I G‖→physicalCubeRMS J G≤physicalCubeRMS I G/2 := by
  let N := Fintype.card ι
  have hN : 0<N := Fintype.card_pos
  let m := N-1
  have hm : Module.finrank ℝ (CoordSpace ι)=m+1 := by rw [finrank_euclideanSpace]; dsimp [m,N] at *; omega
  let v : OrthonormalBasis ι ℝ (CoordSpace ι) := EuclideanSpace.basisFun ι ℝ
  obtain ⟨M,hM,hMb⟩ := smoothTransition_deriv_bound
  obtain ⟨K,hK,hKb⟩ := ballTrim_cutoff_scale (v : ι→CoordSpace ι)
  obtain ⟨L,hL,hLb⟩ := physical_repair_base_const m v
  obtain ⟨C,hC,hCb⟩ := physical_mollifier_derivative_const v
  let b := RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι))
  obtain ⟨θ,η,δ,hθ,hθ1,hθN,hη,hη1,hδ,hparams⟩ := uniform_cube_contraction_parameters N hN c M K L C b
    hc hM hK hL hC.le RadialKernel.spatialBumpMass_pos
  refine ⟨θ,δ,hθ,hθ1,hδ,?_⟩
  intro u F f ε D hε hεδ hD hDδ x₀ s hs hu hF hF' G hG hGe
  dsimp only
  intro hvar hmean
  let I := centeredCube x₀ s hs
  let J := centeredCube x₀ (θ*s) (mul_pos hθ hs)
  let e := physicalCubeRMS I G
  have hI : Dyadic.IsCube I := centeredCube_isCube x₀ s hs
  have hw := centeredCube_width x₀ s hs
  have hJw := centeredCube_width x₀ (θ*s) (mul_pos hθ hs)
  have he : 0≤e := physicalCubeRMS_nonneg _ _
  have hE := physicalCubeRMS_exact I G
  have heD : e^2≤D := by
    have hh := hvar I le_rfl hI
    rw [←physicalCubeMean_eq I G,coordBoxSet_integral I (fun x=>‖G x-physicalCubeMean I G‖^2)] at hh
    rw [hE] at hh
    exact le_of_mul_le_mul_left (hh.trans_eq (mul_comm D (Dyadic.mass I))) (Dyadic.mass_pos I)
  obtain ⟨hsmall,heSmall,hcontract⟩ := hparams ε D e hε hεδ hD hDδ he heD
  have hxI : cubeCenter I=x₀ := centeredCube_center _ _ _
  have hJC : cubeCenter J=cubeCenter I := by rw [centeredCube_center,centeredCube_center]
  have hS : closedBall (cubeCenter I) (s/2)⊆closedBall x₀ (3*s) := by
    rw [hxI]
    exact closedBall_subset_closedBall (by linarith)
  obtain ⟨Z₀,hZ₀,hZ₀s,hZ₀e⟩ := actual_cutoff_extension u F v x₀ s (c/2) hs (by positivity) hF
    (fun x hx=>⟨(hu x hx).1,(hu x hx).2.2.1⟩)
  obtain ⟨Z,hZ,hZs,hZe⟩ := actual_cutoff_extension u F v x₀ s c hs hc hF
    (fun x hx=>⟨(hu x hx).1,(hu x hx).2.2.1⟩)
  have hh := actual_cube_contraction I J s θ c ε η M K L C D e
    hs hθ hc hε hη hη1 hM hK hL hC.le hD he hw hJw hJC hθN hI hMb u F f v
    (hKb (s/2) (by positivity) (cubeCenter I)) m hm hLb hCb hsmall
    (fun x hx=>⟨(hu x (hS hx)).1,(hu x (hS hx)).2.1⟩) hF hF'
    (fun x hx=>(hu x (hS hx)).2.2)
    Z₀ Z hZ₀ hZ₀s (fun x hx=>hZ₀e x (by rwa [hxI] at hx))
    hZ hZs (fun x hx=>hZe x (by rwa [hxI] at hx))
    G hG (fun x hx=>hGe x (by rwa [hxI] at hx)) hmean
    (hE.trans (mul_comm _ _)).le heSmall hvar hcontract
  exact physicalCubeRMS_le J G (e/2) (by positivity) hh

end Brezis

