import RegularCrossRankOpen
import RegularFixedGenericSource
/-! Simultaneously select the moment and rank-specialization literal
polynomial opens at the unscaled original tape. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I : Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def FixedCrossAxesGeneric (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) : Prop :=
  ∀ (J0 J:Finset I) (a r k:Fin 3→K),a≠0 → r≠0 → k≠0 → J0.card=3 →
    activeSlice T (Matrix.vecMulVec a r)=J0→Module.finrank K (commonVKernel T J)=1→
    k∈commonVKernel T J→FixedCrossRankGeneric T eta a k

theorem fixedCrossAxes_open_actual
    (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact) :
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→FixedCrossAxesGeneric T eta := by
  classical
  let a:(Finset I×Finset I)→Fin 3→K:=fun j=>stationAxisChoice T j.1
  let k:(Finset I×Finset I)→Fin 3→K:=fun j=>kernelAxisChoice T j.2
  obtain ⟨p,hp,hgen⟩:=fixedCrossRank_open_family T a k
  refine ⟨p,hp,fun eta he J0 J a r k ha hr hk hJ hset hd hK=>?_⟩
  obtain ⟨s,hs,hsa⟩:=stationAxisChoice_projective h a r ha hr J0 hJ hset
  obtain ⟨t,ht,htk⟩:=kernelAxisChoice_projective T J hd k hk hK
  rw [hsa,htk]
  exact fixedCrossRank_scale_axes T eta _ _ s t hs ht (hgen eta he (J0,J))

theorem rescaleU_fixedCrossAxesGeneric
    (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (s:I→K) (hs:∀ i,s i≠0) (eta:Fin 3→K)
    (h:FixedCrossAxesGeneric T eta):FixedCrossAxesGeneric (T.rescaleU s) eta:=by
  intro J0 J a r k ha hr hk hJ hset hd hK
  rw [rescaleU_activeSlice T s hs] at hset
  exact rescaleU_fixedCrossRankGeneric T eta a k s hs (h J0 J a r k ha hr hk hJ hset hd hK)

theorem exists_lowAtom_profile_combinedAxes_source
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hI:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) (r:MvPolynomial (Fin 3) K) (hr:r≠0) :
    ∃ eta : Fin 3→K,∃ s:I→K,∃ u0:Fin 3→K,(∀ i,s i≠0)∧MvPolynomial.eval eta r≠0∧
      Nonempty (LowAtomNormalizedSource (T.rescaleU s) eta u0)∧FixedAxesGeneric (T.rescaleU s) eta∧
      FixedCrossAxesGeneric (T.rescaleU s) eta∧
      firstSmallStationProfile (Module.finrank K ((T.rescaleU s).conductorD eta))
        (Module.finrank K ((T.rescaleU s).conductorE eta)) (Module.finrank K ((T.rescaleU s).secondZ eta)) := by
  obtain ⟨p,hp,hgen⟩:=fixedCrossAxes_open_actual T hm.1
  obtain ⟨eta,s,u0,hs,he,hsrc,hAxes,hprof⟩:=exists_lowAtom_profile_fixedAxes_source hm hI hAtoms (p*r) (mul_ne_zero hp hr)
  rw [map_mul] at he
  exact ⟨eta,s,u0,hs,(mul_ne_zero_iff.mp he).2,hsrc,hAxes,rescaleU_fixedCrossAxesGeneric T s hs eta (hgen eta (mul_ne_zero_iff.mp he).1),hprof⟩

theorem fixedCrossAxesGeneric_on_gauge
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta:Fin 3→K) (hgen:FixedCrossAxesGeneric T eta)
    (hpoint:PointCapacity T.reverse.rotate) (hV:∀ i,T.V i≠0)
    (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (hL:L*Li=1) (hLi:Li*L=1) (hR:R*Ri=1) (hRi:Ri*R=1)
    (J0 J:Finset I) (a r k:Fin 3→K) (ha:a≠0) (hr:r≠0) (hk:k≠0) (hJ0:J0.card=3) (hJ:4≤J.card)
    (hset:activeSlice (T.gaugePS L Li R Ri) (Matrix.vecMulVec a r)=J0)
    (hK:∀ i∈J,((T.gaugePS L Li R Ri).V i).mulVec k=0) :
    FixedCrossRankGeneric (T.gaugePS L Li R Ri) eta a k := by
  let a0:=Li.mulVec a
  let r0:=Matrix.vecMul r Ri
  let k0:=R.mulVec k
  have ha0:a0≠0:=matrix_mulVec_nonzero_of_left_inverse Li L hL a ha
  have hr0:r0≠0:=matrix_vecMul_nonzero_of_right_inverse Ri R hRi r hr
  have hk0:k0≠0:=matrix_mulVec_nonzero_of_left_inverse R Ri hRi k hk
  have hset0:activeSlice T (Matrix.vecMulVec a0 r0)=J0:=by
    rw [←hset]
    ext i
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,T.gaugePS_gamma]
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  have hK0:∀ i∈J,(T.V i).mulVec k0=0:=by
    intro i hi
    have hh:=hK i hi
    change (T.V i*R).mulVec k=0 at hh
    rwa [←Matrix.mulVec_mulVec] at hh
  have hd:=commonVKernel_finrank_one T J hJ hpoint hV k0 hk0 hK0
  have hh:=hgen J0 J a0 r0 k0 ha0 hr0 hk0 hJ0 hset0 hd hK0
  have hg:=gaugePS_fixedCrossRankGeneric T eta a0 k0 L Li R Ri hLi hR hh
  have heA:L.mulVec a0=a:=by change L.mulVec (Li.mulVec a)=a;rw [Matrix.mulVec_mulVec,hL,Matrix.one_mulVec]
  have heK:Ri.mulVec k0=k:=by change Ri.mulVec (R.mulVec k)=k;rw [Matrix.mulVec_mulVec,hRi,Matrix.one_mulVec]
  rwa [heA,heK] at hg

#print axioms exists_lowAtom_profile_combinedAxes_source
#print axioms fixedCrossAxesGeneric_on_gauge
end M3Atoms
