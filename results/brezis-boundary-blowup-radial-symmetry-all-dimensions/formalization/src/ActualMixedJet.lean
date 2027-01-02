import MixedTargetGeometry

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_trunc_norm (u : V→ℝ) (F : ℝ→ℝ) (v : OrthonormalBasis ι ℝ V)
    (x : V) (c : ℝ) (hf : 0≤F (u x)) :
    Real.sqrt (Algebra.sq (fun i=>truncatedPseudoGradient c u F v i x))=
      targetTrunc c (pseudoModulus u F v x) := by
  let z := truncatedVector c (pseudoVector u F x)
  have he : Algebra.sq (fun i=>truncatedPseudoGradient c u F v i x)=‖z‖^2 := by
    simp_rw [truncatedPseudoGradient_actual_coordinate u F v x c _ hf]
    unfold Algebra.sq Algebra.dot
    simp only [←pow_two]
    exact OrthonormalBasis.sum_sq_inner_left v z
  rw [he,Real.sqrt_sq (norm_nonneg _)]
  unfold z truncatedVector
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (targetSwitch_range _ _ _).1,←pseudoModulus_actual_norm u F v x hf]
  unfold targetTrunc
  ring

theorem actual_trunc_norm_le_modulus (u : V→ℝ) (F : ℝ→ℝ) (v : OrthonormalBasis ι ℝ V)
    (x : V) (c : ℝ) (hf : 0≤F (u x)) :
    Real.sqrt (Algebra.sq (fun i=>truncatedPseudoGradient c u F v i x))≤pseudoModulus u F v x := by
  rw [actual_trunc_norm u F v x c hf]
  unfold targetTrunc
  have hp : 0≤pseudoModulus u F v x := Real.sqrt_nonneg _
  calc
    _ ≤ pseudoModulus u F v x*1 := mul_le_mul_of_nonneg_left (targetSwitch_range _ _ _).2 hp
    _ = _ := mul_one _

theorem actual_trunc_high_control (u : V→ℝ) (F : ℝ→ℝ) (v : OrthonormalBasis ι ℝ V)
    (x : V) (c f ε : ℝ) (hc : 0<c) (hε : 0≤ε) (hεc : ε/(2*c^2)≤1/2)
    (hu : ContDiffAt ℝ 2 u x) (hF : ContDiffAt ℝ 1 F (u x))
    (hF' : HasDerivAt F f (u x)) (hFn : 0≤F (u x)) (hFε : F (u x)≤ε)
    (hPDE : (Δ u) x=f)
    (ha : 2*c≤pseudoModulus u F v x) :
    let A := jacobianComponents v (truncatedPseudoGradient c u F v) x
    let k := pseudoCutoffK c u F v x
    0≤k ∧ k≤ε/(2*c^2) ∧ Algebra.frob A≤4*Algebra.compensatedEnergy A := by
  dsimp only
  let A := jacobianComponents v (truncatedPseudoGradient c u F v) x
  let k := pseudoCutoffK c u F v x
  have hh := actual_pseudo_compensated_jet c u F v x f hc hu hF hF' hFn hPDE (by linarith)
  have hk : 0≤k := hh.1
  have hb : k≤ε/(2*c^2) := pseudoCutoffK_high u F v x c ε hc hFn hFε ha
  have hl : (1-k^2)*Algebra.frob A≤Algebra.compensatedEnergy A := hh.2.2.2.2.2.2
  have hk2 : k≤1/2 := hb.trans hεc
  have hq : k^2≤1/4 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right (show (1:ℝ)/4≤1-k^2 by linarith) (Algebra.frob_nonneg A)
  refine ⟨hk,hb,?_⟩
  change Algebra.frob A≤4*Algebra.compensatedEnergy A
  linarith

theorem actual_trunc_radial_derivative (u : V→ℝ) (F : ℝ→ℝ) (v : OrthonormalBasis ι ℝ V)
    (x : V) (c : ℝ) (hc : 0<c) (hu : ContDiffAt ℝ 2 u x)
    (hF : ContDiffAt ℝ 1 F (u x)) (hFn : 0≤F (u x)) (ha : c<pseudoModulus u F v x) :
    let U := gradientCoordinate u v
    let a := pseudoModulus u F v x
    let g := targetTrunc c a
    let h := deriv (targetTrunc c) a
    let n := fun i=>unitDirection U i x
    let b := fun i=>h*fderiv ℝ (pseudoModulus u F v) x (v i)
    let L := jacobianComponents v (unitDirection U) x
    let A := jacobianComponents v (truncatedPseudoGradient c u F v) x
    Algebra.sq n=1 ∧ Algebra.sq b≤Algebra.frob A ∧
      (∀ i j,A i j=n i*b j+g*L i j) := by
  dsimp only
  let U := gradientCoordinate u v
  let a := pseudoModulus u F v x
  let g := targetTrunc c a
  let h := deriv (targetTrunc c) a
  let n := fun i=>unitDirection U i x
  let b := fun i=>h*fderiv ℝ (pseudoModulus u F v) x (v i)
  let L := jacobianComponents v (unitDirection U) x
  let A := jacobianComponents v (truncatedPseudoGradient c u F v) x
  have hap : 0<a := hc.trans ha
  have hq := (pseudoModulus_pos_speed u F v x hFn hap).1
  have hn : Algebra.sq n=1 := direction_unit U x hq
  have hU : ∀ i,ContDiffAt ℝ 1 (U i) x := fun i=>gradientCoordinate_contDiffAt u v i x hu
  have hL : ∀ j,Algebra.dot n (fun i=>L i j)=0 := fun j=>direction_deriv_tangent U x (v j) hU hq
  have hA : ∀ i j,A i j=n i*b j+g*L i j := fun i j=>truncatedPseudoGradient_fderiv c u F v x (v j) i hu hF hFn hap
  have he := Algebra.orthogonal_frob n b g L hn hL
  have hAe : A=fun i j=>n i*b j+g*L i j := by funext i j; exact hA i j
  have hfr : Algebra.frob A=Algebra.sq b+g^2*Algebra.frob L := by
    rw [hAe]
    exact he
  refine ⟨hn,?_,hA⟩
  change Algebra.sq b≤Algebra.frob A
  rw [hfr]
  linarith [mul_nonneg (sq_nonneg g) (Algebra.frob_nonneg L)]

end Brezis
