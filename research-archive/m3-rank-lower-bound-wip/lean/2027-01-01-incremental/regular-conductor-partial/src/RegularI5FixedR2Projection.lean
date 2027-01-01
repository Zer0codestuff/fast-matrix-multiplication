import RegularI5JordanProjectedAt
/-! Fixed I5 with two independent extra quotient rows: two independent
station-annihilator row tests yield the projected dyad rank budget.
A literal common kernel theta supplies the second response bank. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem projected_response_outer_mem
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (axes:Fin 2→Fin 3)
    (wf wg:partialSecondConductor T eta G) (v theta u:Fin 3→K)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta v) i=0):
    projectedOuterPair v (projectedResponsePair axes wf wg (partialSecondResponse T eta G hB u theta))∈
      (partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg):=by
  rw [←responseDropPair_outer]
  exact ⟨_,partial_native_outer_mem h eta G hB u v theta (fun w i hi=>by rw [hA i hi,zero_mul]),rfl⟩

theorem fixed_I5_projected_rank_budget
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k v theta:Fin 3→K) (hk:k≠0) (hvk:v∉K∙k)
    (hka:dotProduct k a=0) (hva:dotProduct v a=0)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (axes:Fin 2→Fin 3) (wf wg:partialSecondConductor T eta G)
    (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hV:∀ i∉G,T.alpha (Matrix.vecMulVec theta v) i=0):
    Module.finrank K (((partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg)).map (projectedPairEval a))+
      Module.finrank K ((partialSecondResponseSpace T eta G hB).map (projectedResponsePair axes wf wg))+
      Module.finrank K ((pairDropRows axes).comp (partialProbePairAt T eta G hB wf wg theta)).range≤
      Module.finrank K ((partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg)):=by
  let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg)
  let R1:=(partialSecondResponseSpace T eta G hB).map (projectedResponsePair axes wf wg)
  let R2:=((pairDropRows axes).comp (partialProbePairAt T eta G hB wf wg theta)).range
  have hK:∀ r∈R1,projectedOuterPair k r∈L:=by
    intro r hr
    have hle:R1≤L.comap (projectedOuterPair k):=by
      change ((partialSecondResponseSpace T eta G hB).map (projectedResponsePair axes wf wg))≤_
      unfold partialSecondResponseSpace
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨⟨u,t⟩,rfl⟩,rfl⟩
      exact projected_response_outer_mem h eta G hB axes wf wg k t u (fun i hi=>by rw [alpha_outer_eval,hU i hi,zero_dotProduct])
    exact hle hr
  have hT:∀ r∈R2,projectedOuterPair v r∈L:=by
    rintro r ⟨u,rfl⟩
    change projectedOuterPair v (pairDropRows axes (partialProbePairAt T eta G hB wf wg theta u))∈L
    rw [partialProbePairAt_projected_apply]
    exact projected_response_outer_mem h eta G hB axes wf wg v theta u hV
  obtain ⟨x,y,hx0,hx1,hy0,hy1⟩:=dual_probes_of_nonprop k v hk hvk
  exact projected_outer_rank_budget L R1 R2 a k v x y hka hva
    (by rw [dotProduct_comm];exact hx0) (by rw [dotProduct_comm];exact hy0)
    (by rw [dotProduct_comm];exact hx1) (by rw [dotProduct_comm];exact hy1) hK hT

theorem projected_eval_contains_dyad
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a:Fin 3→K)
    (G:Finset I) (axes:Fin 2→Fin 3) (wf wg:partialSecondConductor T eta G) (i:G):
    Matrix.vecMulVec (fun j=>(T.W i.val).mulVec a (axes j)) (partialWordVector T eta G wf wg i)∈
      ((partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg)).map (projectedPairEval a):=by
  classical
  let S:=partialSecondSpanMap T eta G
  let F:=responseDropPair (K:=K) axes wf wg
  let P:=projectedPairEval a
  refine ⟨F (S (Pi.single i 1)),⟨S (Pi.single i 1),⟨Pi.single i 1,rfl⟩,rfl⟩,?_⟩
  have hS (w:partialSecondConductor T eta G):S (Pi.single i 1) w=w.val i•T.W i.val:=by
    change (∑ j:G,((Pi.single i 1:G→K) j*w.val j)•T.W j.val)=_
    simp [Pi.single_apply,ite_mul]
  ext p q
  change (∑ j:Fin 3,a j*(S (Pi.single i 1) (twoWordFrame wf wg q) (axes p) j))=
    ((T.W i.val).mulVec a (axes p))*partialWordVector T eta G wf wg i q
  rw [hS]
  fin_cases q <;>simp [twoWordFrame,partialWordVector,Matrix.mulVec,dotProduct,
    Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem projected_eval_rank_one_right_ruling
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a:Fin 3→K) (G:Finset I)
    (axes:Fin 2→Fin 3) (j:Fin 3) (hcover:∀ p:Fin 3,p=j∨∃ i,axes i=p)
    (wf wg:partialSecondConductor T eta G)
    (hNZ:∀ i:G,partialWordVector T eta G wf wg i≠0)
    (hd:Module.finrank K (((partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg)).map (projectedPairEval a))≤1):
    ∃ b0:Fin 2→K,b0≠0∧∀ i:G,(T.W i.val).mulVec a∈K∙unitVec j∨partialWordVector T eta G wf wg i∈K∙b0:=by
  classical
  let H:=((partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg)).map (projectedPairEval a)
  let l:G→Fin 2→K:=fun i=>fun p=>(T.W i.val).mulVec a (axes p)
  let b:=partialWordVector T eta G wf wg
  have hzero(i:G)(hi:l i=0):(T.W i.val).mulVec a∈K∙unitVec j:=by
    refine Submodule.mem_span_singleton.mpr ⟨(T.W i.val).mulVec a j,?_⟩
    funext p
    rcases hcover p with he|⟨q,hq⟩
    · subst p;simp [unitVec,Pi.smul_apply]
    · have hp:((T.W i.val).mulVec a) p=0:=by rw [←hq];exact congrFun hi q
      by_cases he:p=j
      · rw [he];simp [unitVec,Pi.smul_apply]
      · simp [unitVec,Pi.single_apply,Pi.smul_apply,he,hp]
  by_cases hn:∃ i:G,l i≠0
  · obtain ⟨i0,hi0⟩:=hn
    let V:=Matrix.vecMulVec (l i0) (b i0)
    have hV0:V≠0:=by
      obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hi0
      obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord (hNZ i0)
      intro he
      have hh:=congrFun (congrFun he p) q
      exact (mul_ne_zero hp hq) hh
    have hMem:V∈H:=projected_eval_contains_dyad T eta a G axes wf wg i0
    have hEq:K∙V=H:=Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hMem) (by rw [finrank_span_singleton hV0];exact hd)
    refine ⟨b i0,hNZ i0,fun i=>?_⟩
    by_cases hz:l i=0
    · exact Or.inl (hzero i hz)
    · right
      have hh:Matrix.vecMulVec (l i) (b i)∈H:=projected_eval_contains_dyad T eta a G axes wf wg i
      rw [←hEq] at hh
      obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
      obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hz
      refine Submodule.mem_span_singleton.mpr ⟨(l i q)⁻¹*(t*l i0 q),?_⟩
      funext p
      have he:=congrFun (congrFun ht q) p
      change t*(l i0 q*b i0 p)=l i q*b i p at he
      change (l i q)⁻¹*(t*l i0 q)*b i0 p=b i p
      field_simp [hq]
      linear_combination he
  · push Not at hn
    refine ⟨Pi.single 0 1,by simp,fun i=>Or.inl (hzero i (hn i))⟩

theorem projected_eval_rank_one_right_ruling_general
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a:Fin 3→K) (G:Finset I)
    (axes:Fin 2→Fin 3) (j:Fin 3) (hcover:∀ p:Fin 3,p=j∨∃ i,axes i=p)
    (wf wg:partialSecondConductor T eta G)
    (hd:Module.finrank K (((partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg)).map (projectedPairEval a))≤1):
    ∃ b0:Fin 2→K,b0≠0∧∀ i:G,(T.W i.val).mulVec a∈K∙unitVec j∨partialWordVector T eta G wf wg i∈K∙b0:=by
  classical
  let H:=((partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg)).map (projectedPairEval a)
  let l:G→Fin 2→K:=fun i=>fun p=>(T.W i.val).mulVec a (axes p)
  let b:=partialWordVector T eta G wf wg
  have hzero(i:G)(hi:l i=0):(T.W i.val).mulVec a∈K∙unitVec j:=by
    refine Submodule.mem_span_singleton.mpr ⟨(T.W i.val).mulVec a j,?_⟩
    funext p
    rcases hcover p with he|⟨q,hq⟩
    · subst p;simp [unitVec,Pi.smul_apply]
    · have hp:((T.W i.val).mulVec a) p=0:=by rw [←hq];exact congrFun hi q
      by_cases he:p=j
      · rw [he];simp [unitVec,Pi.smul_apply]
      · simp [unitVec,Pi.single_apply,Pi.smul_apply,he,hp]
  by_cases hn:∃ i:G,l i≠0∧b i≠0
  · obtain ⟨i0,hi0,hb0⟩:=hn
    let V:=Matrix.vecMulVec (l i0) (b i0)
    have hV0:V≠0:=by
      obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hi0
      obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hb0
      intro he
      have hh:=congrFun (congrFun he p) q
      exact (mul_ne_zero hp hq) hh
    have hMem:V∈H:=projected_eval_contains_dyad T eta a G axes wf wg i0
    have hEq:K∙V=H:=Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hMem) (by rw [finrank_span_singleton hV0];exact hd)
    refine ⟨b i0,hb0,fun i=>?_⟩
    by_cases hz:l i=0
    · exact Or.inl (hzero i hz)
    · right
      have hh:Matrix.vecMulVec (l i) (b i)∈H:=projected_eval_contains_dyad T eta a G axes wf wg i
      rw [←hEq] at hh
      obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
      obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hz
      refine Submodule.mem_span_singleton.mpr ⟨(l i q)⁻¹*(t*l i0 q),?_⟩
      funext p
      have he:=congrFun (congrFun ht q) p
      change t*(l i0 q*b i0 p)=l i q*b i p at he
      change (l i q)⁻¹*(t*l i0 q)*b i0 p=b i p
      field_simp [hq]
      linear_combination he
  · push Not at hn
    refine ⟨Pi.single 0 1,by simp,fun i=>?_⟩
    by_cases hz:l i=0
    · exact Or.inl (hzero i hz)
    · right;have hh:=hn i hz;change b i∈K∙(Pi.single 0 1);rw [hh];exact Submodule.zero_mem _

#print axioms fixed_I5_projected_rank_budget
#print axioms projected_eval_contains_dyad
#print axioms projected_eval_rank_one_right_ruling
#print axioms projected_eval_rank_one_right_ruling_general
end M3Atoms
