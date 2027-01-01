import RegularMovingLawOpen
/-! Transport the fixed complementary row selected on the original
tape into the regular chart, leaving the source eta unchanged. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def MovingI4LawOnChart (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3 → K)
    (a s:Fin 3 → K):Prop:=
  ∀ (v r:Fin 3 → K),v ≠ 0  →  r ≠ 0  → (activeSlice T.rotate (Matrix.vecMulVec v r)).card=3 → 
    (∀ i,Matrix.vecMul r (T.U i)≠0 → dotProduct r ((T.U i).mulVec eta)≠0)∧
    ∃ p:Fin 3 → K,dotProduct p a=0∧p∉K∙r∧∀ H:Finset I,
      PairQuotientGeneric eta (retainedRowProbe T H p) (retainedRowProbe T H r) (retainedRowProbe T H p v)

theorem movingLawAxes_on_normalized_gauge
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3 → K) (hgen:MovingLawAxesGeneric T eta)
    (sc:I → K) (hsc:∀ i,sc i≠0) (L Li R Ri:Matrix (Fin 3) (Fin 3) K)
    (hL:L*Li=1) (hLi:Li*L=1) (hRi:Ri*R=1)
    (a s:Fin 3 → K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice ((T.rescaleU sc).gaugePS L Li R Ri) (Matrix.vecMulVec a s)).card=3):
    MovingI4LawOnChart ((T.rescaleU sc).gaugePS L Li R Ri) eta a s:=by
  intro v r hv hr hA
  let T':=(T.rescaleU sc).gaugePS L Li R Ri
  let O:=activeSlice T' (Matrix.vecMulVec a s)
  let A:=activeSlice T'.rotate (Matrix.vecMulVec v r)
  let a0:=Li.mulVec a
  let s0:=Matrix.vecMul s Ri
  let r0:=Matrix.vecMul r L
  have ha0:a0≠0:=matrix_mulVec_nonzero_of_left_inverse Li L hL a ha
  have hs0:s0≠0:=matrix_vecMul_nonzero_of_right_inverse Ri R hRi s hs
  have hr0:r0≠0:=matrix_vecMul_nonzero_of_right_inverse L Li hL r hr
  have hOset:activeSlice T (Matrix.vecMulVec a0 s0)=O:=by
    change activeSlice T (Matrix.vecMulVec a0 s0)=activeSlice ((T.rescaleU sc).gaugePS L Li R Ri) (Matrix.vecMulVec a s)
    rw [←rescaleU_activeSlice T sc hsc]
    ext i
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.gaugePS_gamma]
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  have hAset:activeSlice T.rotate (Matrix.vecMulVec v r0)=A:=(normalized_gauge_alpha_outer_support T sc hsc L Li R Ri v r).symm
  obtain ⟨hrow,p0,hpa,hpr,hG⟩:=hgen O A a0 s0 v r0 ha0 hs0 hv hr0 h3 hA hOset hAset
  let p:=Matrix.vecMul p0 Li
  have hPL:Matrix.vecMul p L=p0:=by change Matrix.vecMul (Matrix.vecMul p0 Li) L=p0;rw [Matrix.vecMul_vecMul,hLi,Matrix.vecMul_one]
  refine ⟨?_,p,?_,?_,?_⟩
  · intro i hi
    have hh:Matrix.vecMul r (T'.U i)=(sc i)⁻¹•Matrix.vecMul r0 (T.U i):=by
      change Matrix.vecMul r (L*((sc i)⁻¹•T.U i))=_
      rw [←Matrix.vecMul_vecMul,Matrix.vecMul_smul]
    have hne:Matrix.vecMul r0 (T.U i)≠0:=fun hz=>hi (by rw [hh,hz,smul_zero])
    rw [Matrix.dotProduct_mulVec,hh,smul_dotProduct,smul_eq_mul,←Matrix.dotProduct_mulVec]
    exact mul_ne_zero (inv_ne_zero (hsc i)) (hrow i hne)
  · change dotProduct (Matrix.vecMul p0 Li) a=0
    rw [←Matrix.dotProduct_mulVec]
    exact hpa
  · intro hm
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
    apply hpr
    exact Submodule.mem_span_singleton.mpr ⟨c,by rw [←hPL,←hc,Matrix.smul_vecMul]⟩
  · intro H
    apply pairQuotientGeneric_transport eta _ _ _ _ _ _
      (diagMul (fun i=>(sc i)⁻¹)) (diagMul_injective_of_nonzero _ (fun i=>inv_ne_zero (hsc i))) 1 1 1
      one_ne_zero one_ne_zero one_ne_zero _ _ _ (hG H)
    · intro x
      rw [one_smul,retainedRowProbe_normalized_gauge T sc L Li R Ri H p x,hPL]
    · intro x
      rw [one_smul];exact retainedRowProbe_normalized_gauge T sc L Li R Ri H r x
    · rw [one_smul,retainedRowProbe_normalized_gauge T sc L Li R Ri H p v,hPL]

#print axioms movingLawAxes_on_normalized_gauge
end M3Atoms
