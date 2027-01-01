import BR09LocalEchelonCorePack
import BR09FastSourceCheckPack


/- SOURCE R09FastSourceRank.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

theorem fast_local_echelon_rank_ge55 (C:CaseData) (R:Fin 55→Fast.SparseRow) (D:Array Fast.LocalEchelonRow)
    (ht:∀i,Fast.fastTableRowCheck C R i=true)
    (hc:∀i,Fast.localCheck C R D i=true)
    (x:Fin 6→K) (hguard:∀i∈C.spec.units,evalP x (factorPoly i)≠0):
    55≤(evalMat (nilBase (K:=K)) x (caseMatrix C.spec C.projected)).rank:=by
  let A:=evalMat (nilBase (K:=K)) x (caseMatrix C.spec C.projected)
  let E:Matrix (Fin 55) (Fin 55) K:=fun i j=>Fast.sparseEval x j (Fast.localAt D i).row
  let S:Submodule K (Fin 55→K):=Submodule.span K (Set.range A.row)
  have hR (i:Fin 55):Fast.evalRow x (R i)∈S:=by
    have he:Fast.evalRow x (R i)=A.row i:=by
      funext j
      exact Fast.fastTable_eval C R ht x i j
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hrow (n:Nat):∀i:Fin 55,i.val=n→Fast.evalRow x (Fast.localAt D i).row∈S:=by
    induction n using Nat.strong_induction_on with
    | ind n ih=>
      intro i hi
      apply Fast.local_row_mem C R D x S i hguard (hc i) (hR i)
      intro j hj
      exact ih j.val (by change j.val < i.val at hj;omega) j rfl
  have hsub:Submodule.span K (Set.range E.row)≤S:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hrow i.val i rfl
  have hmono:=Submodule.finrank_mono hsub
  change Module.finrank K (Submodule.span K (Set.range E.row))≤
      Module.finrank K (Submodule.span K (Set.range A.row)) at hmono
  rw [Matrix.finrank_span_range_row,Matrix.finrank_span_range_row] at hmono
  have hz:E.IsUpperTriangular:=by
    intro i j h
    change Fast.sparseEval x j (Fast.localAt D i).row=0
    rw [Fast.local_lower_eval C R D x i j h.le (hc i)]
    have hne:i≠j:=fun eq=>by rw [eq] at h;exact (lt_irrefl _ h)
    simp [hne]
  have hd (i:Fin 55):E i i≠0:=by
    change Fast.sparseEval x i (Fast.localAt D i).row≠0
    rw [Fast.local_lower_eval C R D x i i le_rfl (hc i),if_pos rfl]
    exact Fast.signedGuardedPoly_ne_zero C x _ _ hguard (Fast.localCheck_parts C R D i (hc i)).2.2.1
  have hdet:E.det≠0:=by
    rw [Matrix.det_of_isUpperTriangular hz]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>hd i)
  have hU:IsUnit E:=(Matrix.isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr hdet)
  rw [Matrix.rank_of_isUnit E hU,Fintype.card_fin] at hmono
  exact hmono

theorem fast_caseProjection_rank_le54 (C:CaseData) (x:Fin 6→K) (base:PTensor)
    (hp:∀a b c,Fast.fastProjectedCell C.spec base C.projected a b c=true)
    (h:RankNine (evalTensor (caseSubstitution x C.spec) base)):
    (residualKoszul (fieldProjected C x)).rank≤54:=by
  obtain ⟨U,V,W,hT⟩:=caseTensor_hasNine x C.spec base h
  change ∀a b c,evalP x (caseTensor C.spec base a b c)=∑i,U i a*V i b*W i c at hT
  let U':Fin 9→Fin 5→K:=fun i a=>
    U i (droppedKeep C.spec.drop a)+if C.spec.w[a.val]?.getD false then U i C.spec.drop else 0
  have hp' (a:Fin 5) (b c:Fin 6):fieldProjected C x a c b=
      evalP x (caseProjected C.spec base a b c):=Fast.fastProjectedCell_sound x C.spec base C.projected a b c (hp a b c)
  have hn:∀a c b,fieldProjected C x a c b=∑i,U' i a*V i b*W i c:=by
    intro a c b
    rw [hp']
    unfold caseProjected U'
    cases hw:C.spec.w[a.val]?.getD false
    · simp [hw,hT]
    · simp [hw,hT,add_mul,Finset.sum_add_distrib]
  simpa using residualKoszul_rank_bound (I:=Fin 9) _ U' V W hn

theorem fast_local_echelon_case_exclusion (C:CaseData) (R:Fin 55→Fast.SparseRow) (D:Array Fast.LocalEchelonRow)
    (x:Fin 6→K) (hguard:∀i∈C.spec.units,evalP x (factorPoly i)≠0)
    (ht:∀i,Fast.fastTableRowCheck C R i=true)
    (hc:∀i,Fast.localCheck C R D i=true)
    (hp:∀a b c,Fast.fastProjectedCell C.spec canonicalBase C.projected a b c=true)
    (h:RankNine (evalTensor (caseSubstitution x C.spec) canonicalBase)):False:=by
  have hr:=fast_local_echelon_rank_ge55 C R D ht hc x hguard
  rw [caseMatrix_eval] at hr
  have hsub:=Matrix.rank_submatrix_le_of_finite_width
    (residualKoszul (fieldProjected C x)) (rowIndex C.spec) (colIndex C.spec)
  have hK:=fast_caseProjection_rank_le54 C x canonicalBase hp h
  omega

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.fast_local_echelon_rank_ge55
#print axioms M3Graph.R09Loc.fast_local_echelon_case_exclusion

#print axioms M3Graph.R09Loc.fast_caseProjection_rank_le54
