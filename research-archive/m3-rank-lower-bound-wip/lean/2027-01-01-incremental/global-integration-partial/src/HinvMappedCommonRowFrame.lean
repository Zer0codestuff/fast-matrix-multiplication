import HinvMappedGroupCounts
import HinvResponseLinearMaps

/-! A cost-three group has an actual common literal V row.
If its response span is the whole two-dimensional bank, the
entire response frame has a common scalar linear factor. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem mapped_common_row_frame
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:HinvMappedFrame T S.S) (j:Fin S.S.n)
    (r:Fin 3→K)
    (hRow:∀i∈activeGroup S.S.g S.S.w j,∃ v:Fin 3→K,T.V i=Matrix.vecMulVec v r)
    (hFull:mappedGroupResponse D j=Submodule.span (SourceClosure K) (Set.range D.b))
    (hQ:∃y:Fin 4→SourceClosure K,(chartResponseFrame D.chart D.b y).det≠0):
    ∃ (l:(Fin 4→SourceClosure K)→ₗ[SourceClosure K]SourceClosure K)
      (A:Matrix (Fin 2) (Fin 2) (SourceClosure K)),l≠0∧A.det≠0∧
      ∀y,chartResponseFrame D.chart D.b y=l y • A := by
  let L:=SourceClosure K
  let e:=sourceClosureEmbedding K
  let T':=extendedSymbolicTape T
  let eta:=extendedSymbolicSource K
  let p:=fun a b=>e (D.probe a b)
  let a:=extendedNode S.S j
  let row:Fin 3→L:=fun q=>e (sourceEmbedding K (r q))
  let l:(Fin 4→L)→ₗ[L]L:=(dotLin row).comp ((normalEvalAt D.chart.N a).comp D.chart.B.equivFun.symm.toLinearMap)
  have hEval(i:activeGroup S.S.g S.S.w j):
      ∃ output:Fin 2→L,∀y,
      coordinateResponseLin (chartResponseColumn T' eta D.chart p i.val) y=l y • output := by
    obtain ⟨v,hv⟩:=hRow i.val i.property
    let col:Fin 3→L:=fun q=>e (sourceEmbedding K (v q))
    refine ⟨e (S.sigma i.val) • probeLin p col,?_⟩
    intro y
    have hgi:S.S.g i.val=j:=((activeGroup_mem S.S.g S.S.w j i.val).mp i.property).1
    have hwi:S.S.w i.val≠0:=((activeGroup_mem S.S.g S.S.w j i.val).mp i.property).2
    have hU:=extendedNode_U_eval S i.val hwi
    rw [hgi] at hU
    have hV:T'.V i.val=Matrix.vecMulVec col row:=by
      change ((T.V i.val).map (sourceEmbedding K)).map e=_
      rw [hv]
      ext q s
      simp [Matrix.vecMulVec_apply,col,row,map_mul]
    let X:= (D.chart.B.equivFun.symm y).val
    have hlEval:l y=dotProduct row (X.mulVec a):=rfl
    rw [coordinate_response_eval D.chart,chart_response_at_coordinates,←D.chart.hPhysical]
    change probeLin p ((T'.V i.val*X*T'.U i.val).mulVec eta)=l y • (e (S.sigma i.val) • probeLin p col)
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hU,Matrix.mulVec_smul,Matrix.mulVec_smul,hV,
      Matrix.vecMulVec_mulVec,op_smul_eq_smul,map_smul,map_smul,←hlEval]
    rw [smul_comm (e (S.sigma i.val))]
  have hSpan(z:Fin 4×Fin 2→L)(hz:z∈mappedGroupResponse D j):
      ∃ output:Fin 2→L,∀y,coordinateResponseLin z y=l y • output := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩:=hz
      exact hEval i
    | zero =>
      exact ⟨0,fun y=>by funext i;simp [coordinateResponseLin]⟩
    | add z z' hz hz' h1 h2 =>
      obtain ⟨u,hu⟩:=h1
      obtain ⟨v,hv⟩:=h2
      refine ⟨u+v,fun y=>?_⟩
      have hh:coordinateResponseLin (z+z') y=coordinateResponseLin z y+coordinateResponseLin z' y:=by
        funext i
        simp [coordinateResponseLin,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      rw [hh,hu,hv,smul_add]
    | smul c z hz h1 =>
      obtain ⟨u,hu⟩:=h1
      refine ⟨c • u,fun y=>?_⟩
      have hh:coordinateResponseLin (c • z) y=c • coordinateResponseLin z y:=by
        funext i
        simp [coordinateResponseLin,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,mul_left_comm]
      rw [hh,hu,smul_comm c (l y)]
  have he(k:Fin 2):∃ output:Fin 2→L,∀y,coordinateResponseLin (D.b k) y=l y • output:=
    hSpan (D.b k) (hFull.symm ▸ Submodule.subset_span ⟨k,rfl⟩)
  choose u hu using he
  let A:Matrix (Fin 2) (Fin 2) L:=fun i j=>u j i
  have hFactor(y:Fin 4→L):chartResponseFrame D.chart D.b y=l y • A:=by
    ext i j
    have hh:=congrFun (chart_frame_column_coordinates D.chart D.b y j) i
    rw [hu] at hh
    exact hh
  obtain ⟨y,hy⟩:=hQ
  rw [hFactor,Matrix.det_smul,Fintype.card_fin] at hy
  have hl:l≠0:=by
    intro hz
    exact hy (by rw [hz,LinearMap.zero_apply,zero_pow (by decide:2≠0),zero_mul])
  exact ⟨l,A,hl,right_ne_zero_of_mul hy,hFactor⟩

set_option pp.fullNames true
#print axioms mapped_common_row_frame
end M3Integration
