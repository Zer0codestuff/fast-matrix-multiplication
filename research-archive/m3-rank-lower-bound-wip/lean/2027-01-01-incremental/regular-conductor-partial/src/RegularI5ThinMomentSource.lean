import RegularI5ThinMomentGauge
import RegularI4ActualLaw
/-! Full finite-source witness for fixed-I5 old-moment transport. The
original station and omitted common U row-kernel are determined by
literal finite supports before eta is selected. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem fixed_I5_moment_on_normalized_gauge
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (hgen:FixedI5MomentAxesGeneric T eta) (hpoint:PointCapacity T) (hU:∀ i,T.U i≠0)
    (sc:I→K) (hsc:∀ i,sc i≠0) (L Li R Ri:Matrix (Fin 3) (Fin 3) K)
    (hL:L*Li=1) (hLi:Li*L=1) (hRi:Ri*R=1)
    (O A:Finset I) (hO:4≤O.card) (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0) (hA:A.card=3)
    (hset:activeSlice ((T.rescaleU sc).gaugePS L Li R Ri) (Matrix.vecMulVec a s)=A)
    (hK:∀ i∈O,Matrix.vecMul k (((T.rescaleU sc).gaugePS L Li R Ri).U i)=0):
    FixedI5MomentGeneric ((T.rescaleU sc).gaugePS L Li R Ri) eta a k O:=by
  let k0:=Matrix.vecMul k L
  let a0:=Li.mulVec a
  let s0:=Matrix.vecMul s Ri
  have hk0:k0≠0:=matrix_vecMul_nonzero_of_right_inverse L Li hL k hk
  have ha0:a0≠0:=matrix_mulVec_nonzero_of_left_inverse Li L hL a ha
  have hs0:s0≠0:=matrix_vecMul_nonzero_of_right_inverse Ri R hRi s hs
  have hK0:∀ i∈O,(T.reverse.rotate.V i).mulVec k0=0:=by
    intro i hi
    have hh:=hK i hi
    change Matrix.vecMul k (L*((sc i)⁻¹•T.U i))=0 at hh
    rw [←Matrix.vecMul_vecMul,Matrix.vecMul_smul] at hh
    have he:Matrix.vecMul k0 (T.U i)=0:=(smul_eq_zero.mp hh).resolve_left (inv_ne_zero (hsc i))
    change ((T.U i).transpose).mulVec k0=0
    rwa [Matrix.mulVec_transpose]
  have hP:PointCapacity T.reverse.rotate.reverse.rotate:=hpoint
  have hV:∀ i,T.reverse.rotate.V i≠0:=by
    intro i hz
    apply hU i
    have hh:=congrArg Matrix.transpose hz
    simpa [MatrixTape.reverse,MatrixTape.rotate] using hh
  have hd:=commonVKernel_finrank_one T.reverse.rotate O hO hP hV k0 hk0 hK0
  have hset0:activeSlice T (Matrix.vecMulVec a0 s0)=A:=by
    rw [←hset]
    change activeSlice T (Matrix.vecMulVec a0 s0)=activeSlice ((T.rescaleU sc).gaugePS L Li R Ri) (Matrix.vecMulVec a s)
    rw [←rescaleU_activeSlice T sc hsc]
    ext i
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.gaugePS_gamma]
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  have hh:=hgen O A a0 s0 k0 ha0 hs0 hk0 hA hset0 hd hK0
  have hres:=hh.rescaleU sc hsc
  have hg:=hres.gaugePS L Li R Ri hL hLi
  have ha':L.mulVec a0=a:=by change L.mulVec (Li.mulVec a)=a;rw [Matrix.mulVec_mulVec,hL,Matrix.one_mulVec]
  have hk':Matrix.vecMul k0 Li=k:=by change Matrix.vecMul (Matrix.vecMul k L) Li=k;rw [Matrix.vecMul_vecMul,hL,Matrix.vecMul_one]
  rwa [ha',hk'] at hg

theorem exists_lowAtom_profile_I5_moment_source
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hI:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) (r:MvPolynomial (Fin 3) K) (hr:r≠0):
    ∃ eta : Fin 3→K,∃ sc:I→K,∃ u0:Fin 3→K,(∀ i,sc i≠0)∧MvPolynomial.eval eta r≠0∧
      Nonempty (LowAtomNormalizedSource (T.rescaleU sc) eta u0)∧FixedAxesGeneric (T.rescaleU sc) eta∧
      FixedCrossAxesGeneric (T.rescaleU sc) eta∧FixedLawAxesGeneric T eta∧MovingLawAxesGeneric T eta∧
      FixedI5MomentAxesGeneric T eta∧
      firstSmallStationProfile (Module.finrank K ((T.rescaleU sc).conductorD eta))
        (Module.finrank K ((T.rescaleU sc).conductorE eta)) (Module.finrank K ((T.rescaleU sc).secondZ eta)):=by
  obtain ⟨p,hp,hgen⟩:=fixed_I5_moment_axes_open_actual T hm.1
  obtain ⟨eta,sc,u0,hsc,he,hsrc,hAxes,hCross,hLaw,hMoving,hprof⟩:=exists_lowAtom_profile_movingLaw_source hm hI hAtoms (p*r) (mul_ne_zero hp hr)
  rw [map_mul] at he
  exact ⟨eta,sc,u0,hsc,(mul_ne_zero_iff.mp he).2,hsrc,hAxes,hCross,hLaw,hMoving,hgen eta (mul_ne_zero_iff.mp he).1,hprof⟩

#print axioms fixed_I5_moment_on_normalized_gauge
#print axioms exists_lowAtom_profile_I5_moment_source
end M3Atoms
