import HinvMappedFrame
import HinvScalarExtensionGroup

/-! The mapped moving chart retains exact active subsets, their
literal pair costs and their projected response ranks. All
rank-one and cost-three implications use the rational literal
projection theorem before extension. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def extendedNode {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (S:RationalZeroStationData T)
    (j:Fin S.n):Fin 3→SourceClosure K:=
  fun q=>sourceClosureEmbedding K (S.A (affineQuad (S.t j)) q)

theorem extendedNode_gauge {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} (D:HinvMappedFrame T S) (j:Fin S.n):
    D.G.mulVec (extendedNode S j)=veroneseHom 1 (sourceClosureEmbedding K (S.t j)) 2 := by
  rw [D.hG]
  let e:=sourceClosureEmbedding K
  have he:(rationalRowGauge S.A).mulVec (S.A (affineQuad (S.t j)))=affineQuad (S.t j):=by
    funext p
    change dotProduct (RationalConic.gaugeDualRows S.A p) (S.A (affineQuad (S.t j)))=_
    rw [RationalConic.gaugeDualRows_apply,S.A.symm_apply_apply]
  funext p
  have hh:=congrArg e (congrFun he p)
  change e (∑q,(rationalRowGauge S.A) p q*S.A (affineQuad (S.t j)) q)=e (affineQuad (S.t j) p) at hh
  simp only [map_sum,map_mul] at hh
  change (∑q,e (rationalRowGauge S.A p q)*e (S.A (affineQuad (S.t j)) q))=_
  rw [hh]
  fin_cases p <;> simp [e,affineQuad,veroneseHom,map_pow]

theorem extendedNode_eval_surjective {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} (D:HinvMappedFrame T S) (j:Fin S.n):
    Function.Surjective (normalEvalAt D.chart.N (extendedNode S j)) := by
  intro y
  let t:=sourceClosureEmbedding K (S.t j)
  obtain ⟨x,hx⟩:=hinv_normal_eval_surjective D.r D.hShort D.hLong 1 t (Or.inl one_ne_zero) y
  have hN:longPhysicalLin D.G x.val∈D.chart.N:=by
    rw [D.chart.hN]
    exact ⟨x.val,x.property,rfl⟩
  refine ⟨⟨longPhysicalLin D.G x.val,hN⟩,?_⟩
  change ((Matrix.of fun s p=>x.val (p,s))*D.G).mulVec (extendedNode S j)=y
  rw [←Matrix.mulVec_mulVec,extendedNode_gauge D j]
  change (rawLongMatrixLin x.val).mulVec (veroneseHom 1 t 2)=y
  rw [rawLong_eval_kernel]
  exact hx

theorem extendedNode_U_eval {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (D:RationalMovingZeroStation T P hd)
    (i:I) (hi:D.S.w i≠0):
    ((extendedSymbolicTape T).U i).mulVec (extendedSymbolicSource K)=
      sourceClosureEmbedding K (D.sigma i) • extendedNode D.S (D.S.g i) := by
  funext q
  have hh:=congrArg (sourceClosureEmbedding K) (congrFun (D.hEval i hi) q)
  simp only [Pi.smul_apply,smul_eq_mul,map_mul] at hh
  change (∑p,sourceClosureEmbedding K ((symbolicTape T).U i q p)*sourceClosureEmbedding K (symbolicSource K p))=_
  simp only [←map_mul,←map_sum]
  exact hh

def mappedGroupResponse {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} (D:HinvMappedFrame T S) (j:Fin S.n):
    Submodule (SourceClosure K) (Fin 4×Fin 2→SourceClosure K):=
  Submodule.span _ (Set.range fun i:activeGroup S.g S.w j=>
    chartResponseColumn (extendedSymbolicTape T) (extendedSymbolicSource K) D.chart
      (fun p q=>sourceClosureEmbedding K (D.probe p q)) i.val)

theorem mappedGroupResponse_le_frame {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} (D:HinvMappedFrame T S) (j:Fin S.n):
    mappedGroupResponse D j≤Submodule.span _ (Set.range D.b):=by
  rw [D.hFrame]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨i.val,rfl⟩

theorem mappedGroupResponse_rank {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:HinvMappedFrame T S.S) (j:Fin S.S.n):
    Module.finrank (SourceClosure K) (mappedGroupResponse D j)=
    Module.finrank (SourceField K)
      ((heldLiteralSpan (symbolicTape T).V (activeGroup S.S.g S.S.w j)).map (projectedVBank D.probe)) := by
  let G:=activeGroup S.S.g S.S.w j
  let e:=sourceClosureEmbedding K
  let p:=fun a b=>e (D.probe a b)
  have he:=group_projected_response_rank (extendedSymbolicTape T) (extendedSymbolicSource K)
    D.chart.N D.chart.B p G (fun i=>e (S.sigma i)) (extendedNode S.S j)
    (fun i hi=>map_ne_zero e |>.mpr (S.hsigma _ ((activeGroup_mem S.S.g S.S.w j i).mp hi).2))
    (fun i hi=>by
      have hh:=extendedNode_U_eval S i ((activeGroup_mem S.S.g S.S.w j i).mp hi).2
      rw [((activeGroup_mem S.S.g S.S.w j i).mp hi).1] at hh
      exact hh)
    (extendedNode_eval_surjective D j)
  change Module.finrank (SourceClosure K) _=Module.finrank (SourceClosure K) (mappedGroupResponse D j) at he
  rw [←he]
  exact projectedGroup_scalar_extension e D.probe (symbolicTape T).V G

theorem mappedGroupResponse_nonzero {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:HinvMappedFrame T S.S) (hV:∀i,T.V i≠0) (j:Fin S.S.n):
    mappedGroupResponse D j≠⊥ := by
  obtain ⟨i,hg,hw⟩:=S.S.hact j
  let G:=activeGroup S.S.g S.S.w j
  have hi:i∈G:=by simp [G,activeGroup,hg,hw]
  have hV0:=symbolic_projectedBank_nonzero D.probe D.hProbe D.hAnn (T.V i) (hV i)
  have hRank0:0<Module.finrank (SourceField K)
      ((heldLiteralSpan (symbolicTape T).V G).map (projectedVBank D.probe)):=by
    by_contra hn
    have hz:((heldLiteralSpan (symbolicTape T).V G).map (projectedVBank D.probe))=⊥:=
      Submodule.finrank_eq_zero.mp (by omega)
    have hh:projectedVBank D.probe ((symbolicTape T).V i)∈
      (heldLiteralSpan (symbolicTape T).V G).map (projectedVBank D.probe):=
        ⟨_,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩,rfl⟩
    rw [hz,Submodule.mem_bot] at hh
    exact hV0 hh
  intro hz
  have hh:=mappedGroupResponse_rank S D j
  rw [hz,finrank_bot] at hh
  change 0=Module.finrank (SourceField K) ((heldLiteralSpan (symbolicTape T).V G).map (projectedVBank D.probe)) at hh
  omega

set_option pp.fullNames true
#print axioms extendedNode_gauge
#print axioms extendedNode_eval_surjective
#print axioms extendedNode_U_eval
#print axioms mappedGroupResponse_le_frame
#print axioms mappedGroupResponse_rank
#print axioms mappedGroupResponse_nonzero
end M3Integration
