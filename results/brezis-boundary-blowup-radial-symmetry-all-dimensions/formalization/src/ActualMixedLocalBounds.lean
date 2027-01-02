import MixedPointwiseAssembly

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem local_pseudo_mixed_bounds (u : V→ℝ) (F : ℝ→ℝ) (v : OrthonormalBasis ι ℝ V)
    (x : V) (f c ε η M : ℝ) (hc : 0<c) (hε : 0≤ε) (hη : 0<η) (hη1 : η≤1) (hM : 0<M)
    (hbound : ∀ t,deriv Real.smoothTransition t≤M)
    (hsmall : ε/(2*c^2)≤1/2 ∧
      (Fintype.card ι:ℝ)^2*((Fintype.card ι:ℝ)+2)*(ε/(2*c^2))*(1+(Fintype.card ι:ℝ)*(8/3)*M)≤η/2)
    (hu : ContDiffAt ℝ 2 u x) (hF : ContDiffAt ℝ 1 F (u x))
    (hF' : HasDerivAt F f (u x)) (hFn : 0≤F (u x)) (hFε : F (u x)≤ε)
    (hPDE : (Δ u) x=f)
    (Z : ι→V→ℝ) (m : ι→ℝ) (hZ : ∀ i,ContDiff ℝ 1 (Z i))
    (hZe : ∀ i,Z i=ᶠ[𝓝 x] truncatedPseudoGradient c u F v i)
    (hm : 32*c≤Real.sqrt (Algebra.sq m)) :
    let E := Algebra.compensatedEnergy (jacobianComponents v Z x)
    let d := meanDisplacementSq Z m x
    let ψ := meanWeight η (8*c) d
    0≤E ∧ ψ*E≤2*mixedTargetEnergy v (meanTargetMap η (8*c) Z m) Z x ∧
      ∀ i j k,|correctedForm (meanTargetMap η (8*c) Z m) Z (targetCorrectionMap c Z m) i j x (v k)|≤
      (16+144*(Fintype.card ι:ℝ)*M)*Real.sqrt (ψ*E)*Real.sqrt (ψ*d) := by
  dsimp only
  let z := fun i=>Z i x
  let A := jacobianComponents v Z x
  let E := Algebra.compensatedEnergy A
  let d := meanDisplacementSq Z m x
  let ψ := meanWeight η (8*c) d
  let g := targetRadiusSq Z x
  let a := pseudoModulus u F v x
  let k := pseudoCutoffK c u F v x
  let t := targetTrunc c a
  let Z₀ := truncatedPseudoGradient c u F v
  have hAeq : A=jacobianComponents v Z₀ x := by
    funext i j
    unfold A jacobianComponents
    rw [(hZe i).fderiv_eq]
  have hze : ∀ i,z i=Z₀ i x := fun i=>(hZe i).self_of_nhds
  have hzEq : z=fun i=>Z₀ i x := funext hze
  have hg : g=Algebra.sq z := targetRadiusSq_eq Z x
  have hd : d=Algebra.sq (z-m) := meanDisplacementSq_eq Z m x
  have hgs : Real.sqrt (Algebra.sq z)=t := by
    rw [hzEq]
    exact actual_trunc_norm u F v x c hFn
  have hta : t≤a := by
    rw [←hgs,hzEq]
    exact actual_trunc_norm_le_modulus u F v x c hFn
  have hE : 0≤E := by
    dsimp [E]
    rw [hAeq]
    exact actual_pseudo_compensated_nonneg c u F v x f hc hu hF hF' hFn hPDE
  have hhigh : 4*c^2<g→Algebra.frob A≤4*E := by
    intro h
    have ht : 2*c<t := by
      have hh := Real.sqrt_lt_sqrt (by positivity : 0≤4*c^2) h
      rw [show (4*c^2:ℝ)=(2*c)^2 by ring,Real.sqrt_sq (by positivity),hg,hgs] at hh
      exact hh
    have ha : 2*c≤a := ht.le.trans hta
    have hh := actual_trunc_high_control u F v x c f ε hc hε hsmall.1 hu hF hF' hFn hFε hPDE ha
    change Algebra.frob A≤4*Algebra.compensatedEnergy A
    rw [hAeq]
    exact hh.2.2
  have hlow : g≤4*c^2→∀ i j l,|Z i x*fderiv ℝ (Z j) x (v l)-Z j x*fderiv ℝ (Z i) x (v l)|≤
        2*Real.sqrt d*Real.sqrt E := by
    intro hlo i j l
    by_cases hac : a≤c
    · have hzero : ∀ i, Z i x=0 := by
        intro i
        rw [←show z i=Z i x from rfl,hze]
        unfold Z₀ truncatedPseudoGradient
        rw [targetTrunc_zero c _ hc hac,zero_mul]
      rw [hzero i,hzero j,zero_mul,zero_mul,sub_self,abs_zero]
      positivity
    · have hap : c<a := lt_of_not_ge hac
      let U := gradientCoordinate u v
      let n := fun i=>unitDirection U i x
      let b := fun i=>deriv (targetTrunc c) a*fderiv ℝ (pseudoModulus u F v) x (v i)
      let L := jacobianComponents v (unitDirection U) x
      have hj := actual_trunc_radial_derivative u F v x c hc hu hF hFn hap
      have hn : Algebra.sq n=1 := hj.1
      have hA : ∀ i j,A i j=n i*b j+t*L i j := by
        intro i j
        rw [hAeq]
        exact hj.2.2 i j
      have hcomp := actual_pseudo_compensated_jet c u F v x f hc hu hF hF' hFn hPDE hap
      have hcontrol : t^2*Algebra.frob L≤E := by
        have hEeq : E=(1-k^2)*Algebra.sq b+t^2*Algebra.frob L := by
          unfold E
          rw [hAeq]
          exact hcomp.2.2.2.2.1
        have hk : 0≤k := hcomp.1
        have hk1 : k≤1 := hcomp.2.1
        rw [hEeq]
        exact le_add_of_nonneg_left (mul_nonneg (by nlinarith) (Algebra.sq_nonneg b))
      have ht : 0≤t := by rw [←hgs]; exact Real.sqrt_nonneg _
      have htrunc : t≤3*c := by
        rw [←hgs,←hg]
        have hh := Real.sqrt_le_sqrt hlo
        rw [show (4*c^2:ℝ)=(2*c)^2 by ring,Real.sqrt_sq (by positivity)] at hh
        linarith
      have hfar := Algebra.low_target_far z m c hc hm (by rwa [hgs])
      have hgd : t≤Real.sqrt d := by rw [hd,←hgs]; exact hfar.2.2
      have h := Algebra.low_target_corrected_bound n b t (Real.sqrt d) E 1 L hn ht (Real.sqrt_nonneg _)
        hE zero_le_one (by simpa using hgd) hcontrol i j l
      have hz : ∀ i,z i=t*n i := fun i=>hze i
      change |z i*A j l-z j*A i l|≤_
      rw [hz i,hz j,hA j l,hA i l]
      simpa only [mul_one] using h
  refine ⟨hE,?_,?_⟩
  · have hψ := meanWeight_range η (8*c) d hη hη1
    by_cases hfar : (8*c)^2≤d
    · have hh := mixed_target_far_identity η (8*c) Z m v x (by positivity) hZ hfar
      change _≤2*mixedTargetEnergy v (meanTargetMap η (8*c) Z m) Z x
      rw [hh]
      change ψ*E≤2*E
      have he : ψ=1 := meanWeight_high η (8*c) d (by positivity) hfar
      rw [he,one_mul]
      linarith
    · have hnear : d<(8*c)^2 := lt_of_not_ge hfar
      have hzh := Algebra.near_mean_high z m c hc hm (by simpa [hd] using hnear)
      rw [hgs] at hzh
      have ha2 : 2*c≤a := (by linarith : 2*c≤t).trans hta
      have hap : c<a := by linarith
      let U := gradientCoordinate u v
      let n := fun i=>unitDirection U i x
      let b := fun i=>deriv (targetTrunc c) a*fderiv ℝ (pseudoModulus u F v) x (v i)
      let β := 2*deriv (meanWeight η (8*c)) d
      have hj := actual_trunc_radial_derivative u F v x c hc hu hF hFn hap
      have hn : Algebra.sq n=1 := hj.1
      have hb : Algebra.sq b≤Algebra.frob A := by rw [hAeq]; exact hj.2.1
      have hcomp := actual_pseudo_compensated_jet c u F v x f hc hu hF hF' hFn hPDE hap
      have hk : 0≤k := hcomp.1
      have hkε : k≤ε/(2*c^2) := pseudoCutoffK_high u F v x c ε hc hFn hFε ha2
      have htr : Algebra.tr A=k*Algebra.dot n b := by rw [hAeq]; exact hcomp.2.2.1
      have hcurl : ∀ i j,A j i-A i j=k*(b i*n j-b j*n i) := by
        rw [hAeq]
        exact hcomp.2.2.2.1
      have hdn : 0≤d := by rw [hd]; exact Algebra.sq_nonneg _
      have hβ := meanWeight_beta_bound η (8*c) d M hη hη1 (by positivity) hdn hnear.le hM hbound
      have hβn : 0≤β := hβ.1
      have hψn : 0≤ψ := hη.le.trans hψ.1
      have hψsmall : (Fintype.card ι : ℝ)^2*((Fintype.card ι : ℝ)+2)*|k| *
          (ψ+β*(Fintype.card ι : ℝ)*Algebra.sq (z-m))≤ψ/2 := by
        let N := (Fintype.card ι : ℝ)
        have hN : 0≤N := by dsimp [N]; positivity
        have hbnd : ψ+β*N*d≤1+N*(8/3)*M := by
          have hh := mul_le_mul_of_nonneg_left hβ.2 hN
          linarith [hψ.2]
        rw [abs_of_nonneg hk,←hd]
        have h := mul_le_mul hkε hbnd (by positivity : 0≤ψ+β*N*d) (by positivity : 0≤ε/(2*c^2))
        have hh := mul_le_mul_of_nonneg_left h (show 0≤N^2*(N+2) by positivity)
        change N^2*(N+2)*k*(ψ+β*N*d)≤ψ/2
        calc
          _ ≤ N^2*(N+2)*(ε/(2*c^2))*(1+N*(8/3)*M) := by nlinarith
          _ ≤ η/2 := hsmall.2
          _ ≤ ψ/2 := by linarith [hψ.1]
      have hnearE := Algebra.near_mean_mixed_lower A n b (z-m) k ψ β hn hb htr hcurl hψn hβn hψsmall
      unfold mixedTargetEnergy
      rw [meanTargetMap_jacobian η (8*c) v Z m x hZ]
      change ψ*E≤2*Algebra.pairFrob (Algebra.radialAction ψ β (z-m) A) (Algebra.nullFlux A)
      linarith
  · exact mixed_corrected_point_bound η c M hη hη1 hc hM hbound Z m v x hZ hm hE hhigh hlow

end Brezis
