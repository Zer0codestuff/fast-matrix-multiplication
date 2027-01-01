import H5GroupedSubtotalCapacity
import H5RowbankIntersection

/-! Native rank-one root test: when all non-ordinary effective factors
belong to its native rowbank, every row of the literal ordinary
subtotal belongs to the intersection of that rowbank and the ordinary
V bank. The exact tape slice, not grouped rank additivity, gives this. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped BigOperators Matrix
variable {F I:Type*} [Field F] [IsAlgClosed F] [Fintype I] [DecidableEq I]

theorem root_ordinary_subtotal_rank_le_intersection
    {T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (a s:Fin 3→F) (J:Finset I)
    (hOutside:∀i∉J,T.gamma (Matrix.vecMulVec a s) i≠0→
      T.V i∈(rootRowBankLin s).range):
    (weightedLiteralUV T J (T.gamma (Matrix.vecMulVec a s))).rank≤
      Module.finrank F (labelSpan (K:=F) T.V J⊓(rootRowBankLin s).range:Submodule F (MatThree F)) := by
  let C:=Matrix.vecMulVec a s
  let M:=weightedLiteralUV T J (T.gamma C)
  let L:=labelSpan (K:=F) T.V J
  let B:=(rootRowBankLin s).range
  have hRow(p:Fin 3×Fin 3):flattenThreeDyad.symm (M.row p)=
      ∑i∈J,(T.gamma C i*T.U i p.1 p.2) • T.V i:=by
    ext q r
    change (∑i:J,T.gamma C i.val • Matrix.vecMulVec
      (flattenThreeDyad (T.U i.val)) (flattenThreeDyad (T.V i.val))) p (q,r)=_
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,flattenThreeDyad,
      LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk]
    change (∑i:J,T.gamma C i.val*(T.U i.val p.1 p.2*T.V i.val q r))=
      ∑i∈J,T.gamma C i*T.U i p.1 p.2*T.V i q r
    have he:(∑i:J,T.gamma C i.val*(T.U i.val p.1 p.2*T.V i.val q r))=
        ∑i∈J,T.gamma C i*(T.U i p.1 p.2*T.V i q r):=by
      rw [←Finset.sum_attach J]
      rfl
    rw [he]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hTotal(p:Fin 3×Fin 3):
      (∑ i,(T.gamma C i*T.U i p.1 p.2) • T.V i)=
        rootRowBankLin s (a p.1 • Pi.single p.2 1) := by
    ext q r
    have he:=h.slice C p.1 p.2 q r
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    change (∑i,T.gamma C i*T.U i p.1 p.2*T.V i q r)=_
    rw [he]
    by_cases hq:p.2=q
    · simp [rootRowBankLin,Matrix.vecMulVec_apply,C,Pi.smul_apply,smul_eq_mul,Pi.single_apply,hq]
    · simp [rootRowBankLin,Matrix.vecMulVec_apply,C,Pi.smul_apply,smul_eq_mul,Pi.single_apply,hq,Ne.symm hq]
  have hOutsideRow(p:Fin 3×Fin 3):
      (∑i∈Finset.univ\J,(T.gamma C i*T.U i p.1 p.2) • T.V i)∈B:=by
    apply Submodule.sum_mem
    intro i hi
    by_cases h0:T.gamma C i=0
    · simp [h0]
    · exact Submodule.smul_mem _ _ (hOutside i (Finset.mem_sdiff.mp hi).2 h0)
  have hInside(p:Fin 3×Fin 3):flattenThreeDyad.symm (M.row p)∈L⊓B:=by
    rw [hRow]
    refine ⟨?_,?_⟩
    · exact Submodule.sum_mem _ (fun i hi=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
    · have hsplit:(∑i∈Finset.univ\J,(T.gamma C i*T.U i p.1 p.2) • T.V i)+
          (∑i∈J,(T.gamma C i*T.U i p.1 p.2) • T.V i)=
          ∑ i,(T.gamma C i*T.U i p.1 p.2) • T.V i:=
        Finset.sum_sdiff (Finset.subset_univ J)
      have hAll:(∑ i,(T.gamma C i*T.U i p.1 p.2) • T.V i)∈B:=by
        rw [hTotal]
        exact ⟨_,rfl⟩
      have hDiff:=B.sub_mem hAll (hOutsideRow p)
      have hEq:(∑ i,(T.gamma C i*T.U i p.1 p.2) • T.V i)-
          (∑i∈Finset.univ\J,(T.gamma C i*T.U i p.1 p.2) • T.V i)=
          (∑i∈J,(T.gamma C i*T.U i p.1 p.2) • T.V i):=by rw [←hsplit];abel
      rw [hEq] at hDiff
      exact hDiff
  have hle:Submodule.span F (Set.range M.row)≤(L⊓B).map flattenThreeDyad.toLinearMap:=by
    apply Submodule.span_le.mpr
    rintro x ⟨p,rfl⟩
    exact ⟨flattenThreeDyad.symm (M.row p),hInside p,flattenThreeDyad.apply_symm_apply _⟩
  change M.rank≤Module.finrank F (L⊓B:Submodule F (MatThree F))
  rw [←Matrix.finrank_span_range_row]
  exact (Submodule.finrank_mono hle).trans (by rw [LinearEquiv.finrank_map_eq])

/-- The passive-root absorption inequality on an exact, rebased tape. -/
theorem root_ordinary_large_intersection
    {T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (a s:Fin 3→F) (J:Finset I) (hw:∀i∈J,T.gamma (Matrix.vecMulVec a s) i≠0)
    (hOutside:∀i∉J,T.gamma (Matrix.vecMulVec a s) i≠0→T.V i∈(rootRowBankLin s).range)
    (hCase:(J.card=5∧4≤Module.finrank F (labelSpan (K:=F) T.V J))∨
      (6≤J.card∧J.card≤8∧5≤Module.finrank F (labelSpan (K:=F) T.V J))):
    2≤Module.finrank F (labelSpan (K:=F) T.V J⊓(rootRowBankLin s).range:Submodule F (MatThree F)) :=
  (small_grouped_subtotal_not_rank_one h hi J _ hw hCase).trans
    (root_ordinary_subtotal_rank_le_intersection h a s J hOutside)

set_option pp.fullNames true
#print axioms root_ordinary_subtotal_rank_le_intersection
#print axioms root_ordinary_large_intersection
end M3Integration
