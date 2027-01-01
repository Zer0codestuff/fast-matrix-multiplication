import RegularLawAxesOpen
/-! Simultaneous transport from the original tape to any normalized
outer gauge. Normalization is an invertible label reweighting, and
both physical row axes pull back by the same literal outer gauge. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem retainedRowProbe_normalized_gauge
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (s:I→K)
    (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (H:Finset I) (r x:Fin 3→K):
    retainedRowProbe ((T.rescaleU s).gaugePS L Li R Ri) H r x=
      diagMul (fun i=>(s i)⁻¹) (retainedRowProbe T H (Matrix.vecMul r L) x):=by
  funext i
  by_cases hi:i∈H
  · change (if i∈H then dotProduct r ((L*((s i)⁻¹•T.U i)).mulVec x) else 0)=((s i)⁻¹)*(if i∈H then dotProduct (Matrix.vecMul r L) ((T.U i).mulVec x) else 0)
    rw [if_pos hi,if_pos hi,←Matrix.mulVec_mulVec,Matrix.smul_mulVec,Matrix.mulVec_smul,dotProduct_smul,Matrix.dotProduct_mulVec,smul_eq_mul]
  · change (if i∈H then _ else 0)=((s i)⁻¹)*(if i∈H then _ else 0)
    simp [hi]

theorem normalized_gauge_alpha_outer_support
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (s:I→K) (hs:∀ i,s i≠0)
    (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (v r:Fin 3→K):
    activeSlice ((T.rescaleU s).gaugePS L Li R Ri).rotate (Matrix.vecMulVec v r)=
      activeSlice T.rotate (Matrix.vecMulVec v (Matrix.vecMul r L)):=by
  ext i
  simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  change Matrix.trace (Matrix.vecMulVec v r*(L*((s i)⁻¹•T.U i)))≠0↔Matrix.trace (Matrix.vecMulVec v (Matrix.vecMul r L)*T.U i)≠0
  rw [←Matrix.mul_assoc,Matrix.vecMulVec_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  exact ⟨fun h hz=>h (by rw [hz,mul_zero]),fun h=>mul_ne_zero (inv_ne_zero (hs i)) h⟩

theorem fixedLawAxes_on_normalized_gauge
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (hgen:FixedLawAxesGeneric T eta)
    (hpoint:PointCapacity T) (hU:∀ i,T.U i≠0)
    (s:I→K) (hs:∀ i,s i≠0) (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (hL:L*Li=1)
    (O A H:Finset I) (hO:4≤O.card) (k r v:Fin 3→K) (hk:k≠0) (hr:r≠0) (hv:v≠0) (hA:A.card=3)
    (hset:activeSlice ((T.rescaleU s).gaugePS L Li R Ri).rotate (Matrix.vecMulVec v r)=A)
    (hK:∀ i∈O,Matrix.vecMul k (((T.rescaleU s).gaugePS L Li R Ri).U i)=0):
    PairQuotientGeneric eta (retainedRowProbe ((T.rescaleU s).gaugePS L Li R Ri) H k)
      (retainedRowProbe ((T.rescaleU s).gaugePS L Li R Ri) H r)
      (retainedRowProbe ((T.rescaleU s).gaugePS L Li R Ri) H k v):=by
  let k0:=Matrix.vecMul k L
  let r0:=Matrix.vecMul r L
  have hk0:k0≠0:=matrix_vecMul_nonzero_of_right_inverse L Li hL k hk
  have hr0:r0≠0:=matrix_vecMul_nonzero_of_right_inverse L Li hL r hr
  have hK0:∀ i∈O,(T.reverse.rotate.V i).mulVec k0=0:=by
    intro i hi
    have hh:=hK i hi
    change Matrix.vecMul k (L*((s i)⁻¹•T.U i))=0 at hh
    rw [←Matrix.vecMul_vecMul,Matrix.vecMul_smul] at hh
    have he:Matrix.vecMul k0 (T.U i)=0:=(smul_eq_zero.mp hh).resolve_left (inv_ne_zero (hs i))
    change ((T.U i).transpose).mulVec k0=0
    rwa [Matrix.mulVec_transpose]
  have hP:PointCapacity T.reverse.rotate.reverse.rotate:=hpoint
  have hV:∀ i,T.reverse.rotate.V i≠0:=by
    intro i hz
    apply hU i
    have hh:=congrArg Matrix.transpose hz
    simpa [MatrixTape.reverse,MatrixTape.rotate] using hh
  have hd:=commonVKernel_finrank_one T.reverse.rotate O hO hP hV k0 hk0 hK0
  have hset0:activeSlice T.rotate (Matrix.vecMulVec v r0)=A:=(normalized_gauge_alpha_outer_support T s hs L Li R Ri v r).symm.trans hset
  have hh:=hgen O A H k0 r0 v hk0 hr0 hv hA hset0 hd hK0
  apply pairQuotientGeneric_transport eta _ _ _ _ _ _ (diagMul (fun i=>(s i)⁻¹)) (diagMul_injective_of_nonzero _ (fun i=>inv_ne_zero (hs i))) 1 1 1 one_ne_zero one_ne_zero one_ne_zero _ _ _ hh
  · intro x;rw [one_smul];exact retainedRowProbe_normalized_gauge T s L Li R Ri H k x
  · intro x;rw [one_smul];exact retainedRowProbe_normalized_gauge T s L Li R Ri H r x
  · rw [one_smul];exact retainedRowProbe_normalized_gauge T s L Li R Ri H k v

#print axioms fixedLawAxes_on_normalized_gauge
end M3Atoms
