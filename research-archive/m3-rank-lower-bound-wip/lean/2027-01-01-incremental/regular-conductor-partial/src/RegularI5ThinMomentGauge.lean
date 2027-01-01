import RegularI5ThinMomentOpen
import RegularLawGauge
/-! Literal moment bank transport under normalization and a P/S
gauge. The retained label weights transform by a single invertible
diagonal operator, and the tester transforms by right multiplication;
its source-column subspace is unchanged. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem stationThinTester_rescale (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (O:Finset I) (a:Fin 3→K)
    (sc:I→K) (hsc:∀ i,sc i≠0):
    stationThinTester (T.rescaleU sc) O a=stationThinTester T O a:=by
  have he:stationInnerKernel (T.rescaleU sc) O a=stationInnerKernel T O a:=by
    ext x
    change (∀ i∈O,((sc i)⁻¹•T.U i).mulVec x∈K∙a)↔∀ i∈O,(T.U i).mulVec x∈K∙a
    constructor
    · intro h i hi
      have hh:=(K∙a).smul_mem (sc i) (h i hi)
      rwa [Matrix.smul_mulVec,smul_smul,mul_inv_cancel₀ (hsc i),one_smul] at hh
    · intro h i hi
      rw [Matrix.smul_mulVec]
      exact (K∙a).smul_mem _ (h i hi)
  rw [stationThinTester,stationThinTester,he]

theorem stationThinMomentBank_rescale (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (O H:Finset I) (a:Fin 3→K) (sc:I→K) (hsc:∀ i,sc i≠0):
    stationThinMomentBank (T.rescaleU sc) O H a=
      (stationThinMomentBank T O H a).map (diagMul (fun i=>(sc i)⁻¹)):=by
  have he(A:Matrix (Fin 3) (Fin 3) K):retainedAlphaFull (T.rescaleU sc) H A=diagMul (fun i=>(sc i)⁻¹) (retainedAlphaFull T H A):=by
    funext i
    rw [retainedAlphaFull_apply]
    change (if i∈H then (T.rescaleU sc).alpha A i else 0)=(sc i)⁻¹*retainedAlphaFull T H A i
    rw [retainedAlphaFull_apply]
    have hAlpha:(T.rescaleU sc).alpha A i=(sc i)⁻¹*T.alpha A i:=rescaleU_rotate_gamma T sc A i
    rw [hAlpha]
    by_cases hi:i∈H <;>simp [hi]
  unfold stationThinMomentBank
  rw [stationThinTester_rescale T O a sc hsc]
  apply le_antisymm
  · rintro _ ⟨A,hA,rfl⟩
    exact ⟨_,⟨A,hA,rfl⟩,(he A).symm⟩
  · rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
    exact ⟨A,hA,he A⟩

theorem stationInnerKernel_gauge (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (O:Finset I) (a:Fin 3→K) (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (hLi:Li*L=1):
    stationInnerKernel (T.gaugePS L Li R Ri) O (L.mulVec a)=stationInnerKernel T O a:=by
  ext x
  change (∀ i∈O,(L*T.U i).mulVec x∈K∙L.mulVec a)↔∀ i∈O,(T.U i).mulVec x∈K∙a
  constructor
  · intro hm i hi
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hm i hi)
    refine Submodule.mem_span_singleton.mpr ⟨t,?_⟩
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_smul] at ht
    have hh:=congrArg Li.mulVec ht
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hLi,Matrix.one_mulVec,Matrix.one_mulVec] at hh
  · intro hm i hi
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hm i hi)
    refine Submodule.mem_span_singleton.mpr ⟨t,?_⟩
    rw [←Matrix.mulVec_mulVec,←ht,Matrix.mulVec_smul]

theorem columnBank_mul_right_mem (H:Submodule K (Fin 3→K))
    (A B:Matrix (Fin 3) (Fin 3) K) (hA:A∈columnBank H):A*B∈columnBank H:=by
  intro j
  have hh:(fun i=>(A*B) i j)=∑ q:Fin 3,B q j•(fun i=>A i q):=by
    funext i
    simp [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [hh]
  exact Submodule.sum_mem _ (fun q hq=>H.smul_mem _ (hA q))

theorem stationThinMomentBank_gauge (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (O H:Finset I) (a:Fin 3→K) (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (hL:L*Li=1) (hLi:Li*L=1):
    stationThinMomentBank (T.gaugePS L Li R Ri) O H (L.mulVec a)=stationThinMomentBank T O H a:=by
  let T':=T.gaugePS L Li R Ri
  have hK:=stationInnerKernel_gauge T O a L Li R Ri hLi
  have he(A:Matrix (Fin 3) (Fin 3) K):retainedAlphaFull T' H A=retainedAlphaFull T H (A*L):=by
    funext i
    rw [retainedAlphaFull_apply,retainedAlphaFull_apply]
    by_cases hi:i∈H
    · rw [if_pos hi,if_pos hi]
      change Matrix.trace (A*(L*T.U i))=Matrix.trace ((A*L)*T.U i)
      rw [Matrix.mul_assoc]
    · simp [hi]
  apply le_antisymm
  · rintro w ⟨A,hA,rfl⟩
    refine ⟨A*L,?_,(he A).symm⟩
    change A∈columnBank (stationInnerKernel T' O (L.mulVec a))⊓(rightApply (L.mulVec a)).ker at hA
    have hCol:=hA.1
    rw [hK] at hCol
    refine ⟨columnBank_mul_right_mem _ A L hCol,?_⟩
    change (A*L).mulVec a=0
    rw [←Matrix.mulVec_mulVec]
    exact hA.2
  · rintro w ⟨A,hA,rfl⟩
    refine ⟨A*Li,?_,?_⟩
    · change A*Li∈columnBank (stationInnerKernel T' O (L.mulVec a))⊓(rightApply (L.mulVec a)).ker
      rw [hK]
      refine ⟨columnBank_mul_right_mem _ A Li hA.1,?_⟩
      change (A*Li).mulVec (L.mulVec a)=0
      rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hLi,Matrix.mul_one]
      exact hA.2
    · rw [he,Matrix.mul_assoc,hLi,Matrix.mul_one]

theorem FixedI5MomentGeneric.rescaleU
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta a k:Fin 3→K} {O:Finset I}
    (h:FixedI5MomentGeneric T eta a k O) (sc:I→K) (hsc:∀ i,sc i≠0):
    FixedI5MomentGeneric (T.rescaleU sc) eta a k O:=by
  intro H
  apply fixed_subspace_open_transport (retainedRowProbe T H k) (retainedRowProbe (T.rescaleU sc) H k)
    (stationThinMomentBank T O H a) (stationThinMomentBank (T.rescaleU sc) O H a)
    (diagMul (fun i=>(sc i)⁻¹)) (diagMul_injective_of_nonzero _ (fun i=>inv_ne_zero (hsc i))) 1 one_ne_zero eta
    (fun x=>by rw [one_smul];funext i;by_cases hi:i∈H <;>simp [retainedRowProbe,hi,MatrixTape.rescaleU,Matrix.smul_mulVec,dotProduct_smul,diagMul,smul_eq_mul])
    (stationThinMomentBank_rescale T O H a sc hsc) (h H)

theorem FixedI5MomentGeneric.gaugePS
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta a k:Fin 3→K} {O:Finset I}
    (h:FixedI5MomentGeneric T eta a k O) (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (hL:L*Li=1) (hLi:Li*L=1):
    FixedI5MomentGeneric (T.gaugePS L Li R Ri) eta (L.mulVec a) (Matrix.vecMul k Li) O:=by
  intro H
  have hP:retainedRowProbe (T.gaugePS L Li R Ri) H (Matrix.vecMul k Li)=retainedRowProbe T H k:=by
    apply LinearMap.ext
    intro x
    funext i
    by_cases hi:i∈H
    · change (if i∈H then dotProduct (Matrix.vecMul k Li) ((L*T.U i).mulVec x) else 0)=_
      simp only [hi,if_pos,retainedRowProbe,LinearMap.coe_mk,AddHom.coe_mk]
      rw [←Matrix.mulVec_mulVec,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hLi,Matrix.one_mulVec]
    · simp [retainedRowProbe,hi]
  rw [hP,stationThinMomentBank_gauge T O H a L Li R Ri hL hLi]
  exact h H

#print axioms stationThinMomentBank_rescale
#print axioms stationThinMomentBank_gauge
#print axioms FixedI5MomentGeneric.rescaleU
#print axioms FixedI5MomentGeneric.gaugePS
end M3Atoms
