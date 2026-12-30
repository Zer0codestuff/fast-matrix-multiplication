import CHigh222Proof16

/-! Canonical source body: HighDoubleZero -/

/-! Opposite disjoint actual A/C saturation witnesses, sharing the
same exterior. This is the physical algebra of [14,11,1]. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]

def other (g:Fin 2):Fin 2:=if g=0 then 1 else 0
theorem other_ne (g:Fin 2):g≠other g:=by fin_cases g <;>decide

theorem normal_ker_two (p:(Fin 3 → K)) (hp:p≠0):Module.finrank K (dotLin p).ker=2:=by
  have he:=nonzeroForm_ker_finrank (dotLin p) (fun hz=>hp (dotLin_injective (by simpa using hz)))
  rw [Module.finrank_fintype_fun_eq_card] at he
  simp at he
  omega

theorem zero_double_split_impossible {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} (hT:T.IsMinimal) (hI:Fintype.card I≤21)
    (q p a s:(Fin 3 → K)) (hq:q≠0) (hp:p≠0) (ha:a≠0) (hs:s≠0) (hpa:dotProduct p a=0)
    (IA IC:Finset I) (h8:IA.card=8)
    (hA:∀i∈IA,wRow T.rotate p i=0) (hC:∀i∈IC,wRow T.reverse.rotate a i=0)
    (hA3:(activeSlice T.rotate (Matrix.vecMulVec q p)).card=3)
    (hC3:(activeSlice T.reverse.rotate (Matrix.vecMulVec s a)).card=3)
    (hdis:Disjoint (activeSlice T.rotate (Matrix.vecMulVec q p))
      (activeSlice T.reverse.rotate (Matrix.vecMulVec s a)))
    (C:TwinPlaneSplit T.rotate q p IA) (D:TwinPlaneSplit T.reverse.rotate s a IC)
    (he:C.group 0∪C.group 1=D.group 0∪D.group 1):False:=by
  classical
  have hU:=group_U_direct hT.1.rotate hq hp hA3 hA C
  have hV:=group_U_direct hT.1.reverse.rotate hs ha hC3 hC D
  have hG:∀g,Module.finrank K (labelSpan (K:=K) T.V (C.group g))=3:=hU.1
  have hH:Disjoint (labelSpan (K:=K) T.V (D.group 0)) (labelSpan (K:=K) T.V (D.group 1)):=by
    apply disjoint_of_transpose_spans T.V _ _
    exact hV.2.1
  have hcell:∀g h,Module.finrank K (labelSpan (K:=K) T.V (cell C.group D.group g h))≤2:=by
    intro g h
    let X:=labelSpan (K:=K) T.V (C.group g)
    let Y:=labelSpan (K:=K) T.V (D.group h)
    let R:Submodule K (Fin 3 → K):=(dotLin (D.normal (other h))).ker
    have hx:X≤columnBank (dotLin (C.normal (other g))).ker:=
      colplane_span T.V _ _ (C.companion g (other g) (other_ne g))
    have hy:Y≤rowOnlyBank R:=rowplane_of_transpose_colplane T.V _ R (D.companion h (other h) (other_ne h))
    have hi:Disjoint X (pointBank q):=hU.2.2 g
    have hdim:=column_row_cell_cap (C.normal (other g)) (C.normal g) q
      (C.normalNonzero _) (C.normalDistinct g (other g) (other_ne g)) hq
      (C.normalStationZero _) (C.normalStationZero _) X Y R hx hi hy
    have hR:Module.finrank K R=2:=normal_ker_two _ (D.normalNonzero _)
    rw [hR] at hdim
    have hle:labelSpan (K:=K) T.V (cell C.group D.group g h)≤X⊓Y:=
      le_inf (literal_span_mono _ Finset.inter_subset_left) (literal_span_mono _ Finset.inter_subset_right)
    exact (Submodule.finrank_mono hle).trans hdim
  have hE:∀g i,i∈C.group g → i∉IA:=by
    intro g i hi
    have hh:i∈C.group 0∪C.group 1:=by fin_cases g;exact Finset.mem_union_left _ hi;exact Finset.mem_union_right _ hi
    exact ((C.exterior i).mp hh).1
  have hplane:∀i∈IA,leftApply p (T.U i)=0:=by
    intro i hi;rw [leftApply_eq_vecMul];exact hA i hi
  have hu:∀g i,i∈C.group g → leftApply p (T.U i)≠0∧leftApply p (T.U i)∈K∙C.normal g:=by
    intro g i hi
    rw [leftApply_eq_vecMul]
    exact ⟨C.rowNonzero g i hi,C.rowLine g i hi⟩
  have hv:∀g i,i∈D.group g→(T.W i).mulVec a≠0∧(T.W i).mulVec a∈K∙D.normal g:=by
    intro g i hi
    rw [←transpose_rightCol T a i]
    exact ⟨D.rowNonzero g i hi,D.rowLine g i hi⟩
  have hKnown:∀i,i∉C.group 0∪C.group 1 → leftApply p (T.U i)=0∨(T.W i).mulVec a=0:=by
    intro i hi
    by_cases hI:i∈IA
    · exact Or.inl (hplane i hI)
    · by_cases hJ:i∈IC
      · exact Or.inr (by rw [←transpose_rightCol T a i];exact hC i hJ)
      · exfalso
        have hiA:i∈activeSlice T.rotate (Matrix.vecMulVec q p):=by
          by_contra hn;exact hi ((C.exterior i).mpr ⟨hI,hn⟩)
        have hiC:i∈activeSlice T.reverse.rotate (Matrix.vecMulVec s a):=by
          by_contra hn;exact hi (he.symm ▸ (D.exterior i).mpr ⟨hJ,hn⟩)
        exact Finset.disjoint_left.mp hdis hiA hiC
  exact zero_cell_saturation_impossible hT hI p a hp hpa IA h8 hplane C.group D.group he hG hH hcell hE
    C.normal D.normal C.normalNonzero D.normalNonzero C.normalDistinct D.normalDistinct hu hv hKnown

#print axioms normal_ker_two
#print axioms zero_double_split_impossible
end M3High222
