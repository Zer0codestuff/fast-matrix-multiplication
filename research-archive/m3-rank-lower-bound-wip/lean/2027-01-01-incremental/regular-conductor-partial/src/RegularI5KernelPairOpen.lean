import RegularI5ThinMomentGauge
import RegularI5ThinMomentSource
/-! An additional finite open needed when the Jordan pure second
direction is compared with the literal common kernel of the two
omitted extra rows. The kernel is chosen before eta, as is the
omitted literal V kernel; both are transported projectively. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def FixedI5KernelPairGeneric (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta a k:Fin 3→K) (O:Finset I):Prop:=
  ∀ i:I,eta∉(stationInnerKernel T O a)⊔(K∙(T.V i).mulVec k)

def FixedI5KernelPairAxesGeneric (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K):Prop:=
  ∀ (O A:Finset I) (a s k:Fin 3→K),a≠0→s≠0→k≠0→A.card=3→
    activeSlice T (Matrix.vecMulVec a s)=A→
    Module.finrank K (commonVKernel T O)=1→k∈commonVKernel T O→
    Module.finrank K (stationInnerKernel T O a)=1→
    FixedI5KernelPairGeneric T eta a k O

theorem stationInnerKernel_scale (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (O:Finset I) (a:Fin 3→K) (c:K) (hc:c≠0):
    stationInnerKernel T O (c•a)=stationInnerKernel T O a:=by
  ext x
  change (∀ i∈O,(T.U i).mulVec x∈K∙(c•a))↔∀ i∈O,(T.U i).mulVec x∈K∙a
  rw [Submodule.span_singleton_smul_eq hc.isUnit]

theorem stationInnerKernel_rescaleU (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (O:Finset I) (a:Fin 3→K) (sc:I→K) (hsc:∀ i,sc i≠0):
    stationInnerKernel (T.rescaleU sc) O a=stationInnerKernel T O a:=by
  ext x
  change (∀ i∈O,((sc i)⁻¹•T.U i).mulVec x∈K∙a)↔∀ i∈O,(T.U i).mulVec x∈K∙a
  constructor
  · intro hm i hi
    have hh:=(K∙a).smul_mem (sc i) (hm i hi)
    rwa [Matrix.smul_mulVec,smul_smul,mul_inv_cancel₀ (hsc i),one_smul] at hh
  · intro hm i hi
    rw [Matrix.smul_mulVec]
    exact (K∙a).smul_mem _ (hm i hi)

theorem fixed_I5_kernel_pair_axes_open (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact):
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→FixedI5KernelPairAxesGeneric T eta:=by
  classical
  let J:=Finset I×Finset I×I
  let H:J→Submodule K (Fin 3→K):=fun j=>stationInnerKernel T j.1 (stationAxisChoice T j.2.1)⊔
    (K∙(T.V j.2.2).mulVec (kernelAxisChoice T j.1))
  obtain ⟨p,hp,hgen⟩:=finite_proper_subspace_avoidance_open H
  refine ⟨p,hp,fun eta he O A a s k ha hs hk hA hset hd hK hDim i=>?_⟩
  obtain ⟨c,hc,hqa⟩:=stationAxisChoice_projective h a s ha hs A hA hset
  obtain ⟨d,hd0,hqk⟩:=kernelAxisChoice_projective T O hd k hk hK
  let j:J:=(O,A,i)
  have heq:stationInnerKernel T O a⊔(K∙(T.V i).mulVec k)=H j:=by
    change stationInnerKernel T O a⊔(K∙(T.V i).mulVec k)=_
    rw [hqa,stationInnerKernel_scale T O _ c hc,hqk,Matrix.mulVec_smul,Submodule.span_singleton_smul_eq hd0.isUnit]
  rw [heq]
  apply hgen eta he j
  rw [←heq]
  intro hh
  have hdims:=Submodule.finrank_sup_add_finrank_inf_eq (stationInnerKernel T O a) (K∙(T.V i).mulVec k)
  rw [hh,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hDim] at hdims
  have hline:Module.finrank K (K∙(T.V i).mulVec k)≤1:=(finrank_span_le_card _).trans (by simp)
  omega

theorem fixed_I5_kernel_pair_on_normalized_gauge
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (hgen:FixedI5KernelPairAxesGeneric T eta) (hpoint:PointCapacity T.reverse.rotate) (hV:∀ i,T.V i≠0)
    (sc:I→K) (hsc:∀ i,sc i≠0) (L Li R Ri:Matrix (Fin 3) (Fin 3) K)
    (hL:L*Li=1) (hLi:Li*L=1) (hR:R*Ri=1) (hRi:Ri*R=1)
    (O A:Finset I) (hO:4≤O.card) (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0) (hA:A.card=3)
    (hset:activeSlice ((T.rescaleU sc).gaugePS L Li R Ri) (Matrix.vecMulVec a s)=A)
    (hK:∀ i∈O,(((T.rescaleU sc).gaugePS L Li R Ri).V i).mulVec k=0)
    (hDim:Module.finrank K (stationInnerKernel ((T.rescaleU sc).gaugePS L Li R Ri) O a)=1):
    FixedI5KernelPairGeneric ((T.rescaleU sc).gaugePS L Li R Ri) eta a k O:=by
  let a0:=Li.mulVec a
  let s0:=Matrix.vecMul s Ri
  let k0:=R.mulVec k
  have ha0:a0≠0:=matrix_mulVec_nonzero_of_left_inverse Li L hL a ha
  have hs0:s0≠0:=matrix_vecMul_nonzero_of_right_inverse Ri R hRi s hs
  have hk0:k0≠0:=matrix_mulVec_nonzero_of_left_inverse R Ri hRi k hk
  have hVeq(i:I):(((T.rescaleU sc).gaugePS L Li R Ri).V i).mulVec k=(T.V i).mulVec k0:=by
    change (T.V i*R).mulVec k=_
    rw [←Matrix.mulVec_mulVec]
  have hK0:∀ i∈O,(T.V i).mulVec k0=0:=by intro i hi;rw [←hVeq];exact hK i hi
  have hd:=commonVKernel_finrank_one T O hO hpoint hV k0 hk0 hK0
  have hset0:activeSlice T (Matrix.vecMulVec a0 s0)=A:=by
    rw [←hset]
    change activeSlice T (Matrix.vecMulVec a0 s0)=activeSlice ((T.rescaleU sc).gaugePS L Li R Ri) (Matrix.vecMulVec a s)
    rw [←rescaleU_activeSlice T sc hsc]
    ext i
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.gaugePS_gamma]
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  have ha':L.mulVec a0=a:=by change L.mulVec (Li.mulVec a)=a;rw [Matrix.mulVec_mulVec,hL,Matrix.one_mulVec]
  have hGeo:stationInnerKernel ((T.rescaleU sc).gaugePS L Li R Ri) O a=stationInnerKernel T O a0:=by
    rw [←ha',stationInnerKernel_gauge _ O a0 L Li R Ri hLi,stationInnerKernel_rescaleU T O a0 sc hsc]
  rw [hGeo] at hDim
  intro i
  rw [hGeo,hVeq]
  exact hgen O A a0 s0 k0 ha0 hs0 hk0 hA hset0 hd hK0 hDim i

theorem exists_lowAtom_profile_I5_full_moment_source
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hI:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) (r:MvPolynomial (Fin 3) K) (hr:r≠0):
    ∃ eta : Fin 3→K,∃ sc:I→K,∃ u0:Fin 3→K,(∀ i,sc i≠0)∧MvPolynomial.eval eta r≠0∧
      Nonempty (LowAtomNormalizedSource (T.rescaleU sc) eta u0)∧FixedAxesGeneric (T.rescaleU sc) eta∧
      FixedCrossAxesGeneric (T.rescaleU sc) eta∧FixedLawAxesGeneric T eta∧MovingLawAxesGeneric T eta∧
      FixedI5MomentAxesGeneric T eta∧FixedI5KernelPairAxesGeneric T eta∧
      firstSmallStationProfile (Module.finrank K ((T.rescaleU sc).conductorD eta))
        (Module.finrank K ((T.rescaleU sc).conductorE eta)) (Module.finrank K ((T.rescaleU sc).secondZ eta)):=by
  obtain ⟨p,hp,hgen⟩:=fixed_I5_kernel_pair_axes_open T hm.1
  obtain ⟨eta,sc,u0,hsc,he,hsrc,hAxes,hCross,hLaw,hMoving,hMoment,hprof⟩:=
    exists_lowAtom_profile_I5_moment_source hm hI hAtoms (p*r) (mul_ne_zero hp hr)
  rw [map_mul] at he
  exact ⟨eta,sc,u0,hsc,(mul_ne_zero_iff.mp he).2,hsrc,hAxes,hCross,hLaw,hMoving,hMoment,hgen eta (mul_ne_zero_iff.mp he).1,hprof⟩

#print axioms exists_lowAtom_profile_I5_full_moment_source
#print axioms fixed_I5_kernel_pair_axes_open
#print axioms fixed_I5_kernel_pair_on_normalized_gauge
end M3Atoms
