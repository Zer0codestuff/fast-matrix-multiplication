import HinvMappedGroupCounts
import HinvAbstractResponseGroups

/-! Invertible short Hankel branch of the genuinely moving
zero-station d3/e5 chart. The effective pair compression,
rank-two response geometry and common-row exception are all
derived from the literal tape. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem chart_frame_det_zero_small_span {F:Type*} [Field F]
    {r:Fin 7→Fin 3→F} {G:MatThree F} (C:HinvCoordinateChart r G) (b:Fin 2→Fin 4×Fin 2→F)
    (hRank:Module.finrank F (Submodule.span F (Set.range b))≤1):
    ∀y,(chartResponseFrame C b y).det=0 := by
  intro y
  let f:=responseAtNormal C.N C.B (C.B.equivFun.symm y)
  have he:Submodule.span F (Set.range (chartResponseFrame C b y).col)=
      (Submodule.span F (Set.range b)).map f:=by
    rw [Submodule.map_span,←Set.range_comp]
    rfl
  have hh:=(Submodule.finrank_map_le (f:=f) (p:=Submodule.span F (Set.range b))).trans hRank
  rw [←he,Matrix.finrank_span_range_col] at hh
  by_contra hn
  have hRank':(chartResponseFrame C b y).rank=2:=by
    rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin]
  omega

theorem mapped_hinv_small_frame_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:HinvMappedFrame T S.S)
    (hV:∀i,T.V i≠0)
    (hsmall:Module.finrank (SourceClosure K) (Submodule.span (SourceClosure K) (Set.range D.b))≤1):False := by
  let L:=SourceClosure K
  let e:=sourceClosureEmbedding K
  let R:=Submodule.span L (Set.range D.b)
  have hn8:8≤S.S.n:=S.hn
  let t:Fin S.S.n→L:=fun j=>e (S.S.t j)
  have ht:Function.Injective t:=e.injective.comp S.S.ht
  have hL(j:Fin S.S.n):mappedGroupResponse D j≤R:=mappedGroupResponse_le_frame D j
  have hL0(j:Fin S.S.n):mappedGroupResponse D j≠⊥:=mappedGroupResponse_nonzero S D hV j
  have hz:=mappedGroupResponse_node_zero S D
  change Module.finrank L R≤1 at hsmall
  have hn:0<S.S.n:=by omega
  let j0:Fin S.S.n:=⟨0,hn⟩
  obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (hL0 j0)
  have hline:L∙v=R:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (hL j0 hv)) (by rw [finrank_span_singleton hv0];exact hsmall)
  have hEq(j:Fin S.S.n):mappedGroupResponse D j=L∙v:=by
    rw [hline]
    apply Submodule.eq_of_le_of_finrank_le (hL j)
    have hd0:0<Module.finrank L (mappedGroupResponse D j):=
      Nat.pos_of_ne_zero (fun hz=>hL0 j (Submodule.finrank_eq_zero.mp hz))
    have hR1:Module.finrank L R=1:=by rw [←hline,finrank_span_singleton hv0]
    change Module.finrank L R≤Module.finrank L (mappedGroupResponse D j)
    rw [hR1]
    exact hd0
  exact hinv_one_response_terminal D.chart D.b D.hGuard
    (chart_frame_det_zero_small_span D.chart D.b hsmall) v hv0 t ht (by rw [Fintype.card_fin];omega)
    (mappedGroupResponse D) hEq hz

set_option pp.fullNames true
#print axioms chart_frame_det_zero_small_span
#print axioms mapped_hinv_small_frame_impossible
end M3Integration
