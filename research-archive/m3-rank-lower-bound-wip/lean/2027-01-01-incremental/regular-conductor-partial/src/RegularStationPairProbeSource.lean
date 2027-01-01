import RegularStationPairProbeOpen
/-! Genuine finite station-pair generic witness on the normalized
regular chart. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem StationPairAxesGeneric.rescaleU
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}
    (h:StationPairAxesGeneric T eta) (s:I→K) (hs:∀ i,s i≠0):
    StationPairAxesGeneric (T.rescaleU s) eta:=by
  intro J0 J a r k ha hr hk hJ hset hd hK
  rw [rescaleU_activeSlice T s hs] at hset
  exact (h J0 J a r k ha hr hk hJ hset hd hK).rescaleU s hs

theorem stationPairAxesGeneric_on_gauge
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta:Fin 3→K) (hgen:StationPairAxesGeneric T eta)
    (hpoint:PointCapacity T.reverse.rotate) (hV:∀ i,T.V i≠0)
    (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (hL:L*Li=1) (hLi:Li*L=1) (hR:R*Ri=1) (hRi:Ri*R=1)
    (J0 J:Finset I) (a r k:Fin 3→K) (ha:a≠0) (hr:r≠0) (hk:k≠0) (hJ0:J0.card=3) (hJ:4≤J.card)
    (hset:activeSlice (T.gaugePS L Li R Ri) (Matrix.vecMulVec a r)=J0)
    (hK:∀ i∈J,((T.gaugePS L Li R Ri).V i).mulVec k=0) :
    StationPairProbeGeneric (T.gaugePS L Li R Ri) eta a k := by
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
  have hg:=hh.gaugePS L Li R Ri hLi hR
  have heA:L.mulVec a0=a:=by change L.mulVec (Li.mulVec a)=a;rw [Matrix.mulVec_mulVec,hL,Matrix.one_mulVec]
  have heK:Ri.mulVec k0=k:=by change Ri.mulVec (R.mulVec k)=k;rw [Matrix.mulVec_mulVec,hRi,Matrix.one_mulVec]
  rwa [heA,heK] at hg


theorem exists_lowAtom_profile_stationPair_source
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hI:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) (r:MvPolynomial (Fin 3) K) (hr:r≠0):
    ∃ eta : Fin 3→K,∃ sc:I→K,∃ u0:Fin 3→K,(∀ i,sc i≠0)∧MvPolynomial.eval eta r≠0∧
      Nonempty (LowAtomNormalizedSource (T.rescaleU sc) eta u0)∧FixedAxesGeneric (T.rescaleU sc) eta∧
      FixedCrossAxesGeneric (T.rescaleU sc) eta∧FixedLawAxesGeneric T eta∧MovingLawAxesGeneric T eta∧
      FixedI5MomentAxesGeneric T eta∧StationPairAxesGeneric (T.rescaleU sc) eta∧
      firstSmallStationProfile (Module.finrank K ((T.rescaleU sc).conductorD eta))
        (Module.finrank K ((T.rescaleU sc).conductorE eta)) (Module.finrank K ((T.rescaleU sc).secondZ eta)):=by
  obtain ⟨p,hp,hgen⟩:=station_pair_axes_open_actual T hm.1
  obtain ⟨eta,sc,u0,hsc,he,hsrc,hAxes,hCross,hLaw,hMoving,hMoment,hprof⟩:=exists_lowAtom_profile_I5_moment_source hm hI hAtoms (p*r) (mul_ne_zero hp hr)
  rw [map_mul] at he
  exact ⟨eta,sc,u0,hsc,(mul_ne_zero_iff.mp he).2,hsrc,hAxes,hCross,hLaw,hMoving,hMoment,
    (hgen eta (mul_ne_zero_iff.mp he).1).rescaleU sc hsc,hprof⟩

#print axioms stationPairAxesGeneric_on_gauge
#print axioms exists_lowAtom_profile_stationPair_source
end M3Atoms
