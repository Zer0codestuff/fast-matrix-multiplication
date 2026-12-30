import CHigh222Proof18
import CHigh222Proof04

/-! Canonical source body: HighDoublePoint -/

/-! Opposite B/C witnesses with common exterior. The two literal
second banks of every split are independent five-term banks in U
and U-transpose. Known double-sandwich survivors lie on the shared
native pointline; no normalization of their scalar mass is required.
Physical algebra of [10,11,3]. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]

theorem point_double_split_impossible {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} (hT:T.BrentExact) (hI:Fintype.card I≤21)
    (t r s a:(Fin 3 → K)) (ht:t≠0) (hr:r≠0) (hs:s≠0) (ha:a≠0)
    (IB IC:Finset I) (hB:∀i∈IB,wRow T.rotate.rotate r i=0) (hC:∀i∈IC,wRow T.reverse.rotate a i=0)
    (hB3:(activeSlice T.rotate.rotate (Matrix.vecMulVec t r)).card=3)
    (hC3:(activeSlice T.reverse.rotate (Matrix.vecMulVec s a)).card=3)
    (C:TwinPlaneSplit T.rotate.rotate t r IB) (D:TwinPlaneSplit T.reverse.rotate s a IC)
    (he:C.group 0∪C.group 1=D.group 0∪D.group 1):False:=by
  classical
  have hGdim:∀g,Module.finrank K (labelSpan (K:=K) T.U (C.group g))=5:=by
    intro g;exact (group_V_independent hT.rotate.rotate ht hr hB3 hB C g (other g) (other_ne g)).1
  have hGli:∀g,LinearIndependent K (fun i:{i // i∈C.group g}=>T.U i):=by
    intro g;exact (group_V_independent hT.rotate.rotate ht hr hB3 hB C g (other g) (other_ne g)).2
  have hHli:∀g,LinearIndependent K (fun i:{i // i∈D.group g}=>T.U i):=by
    intro g
    apply independent_of_transpose_spans T.U (D.group g)
    exact (group_V_independent hT.reverse.rotate hs ha hC3 hC D g (other g) (other_ne g)).2
  have hGrow:∀g,rowOnlyBank (P:=Fin 3) (K∙r)≤labelSpan (K:=K) T.U (C.group g):=by
    intro g;exact group_V_rowbank hT.rotate.rotate ht hr hB3 hB C g (other g) (other_ne g)
  have hHcol:∀g,pointBank (Q:=Fin 3) a≤labelSpan (K:=K) T.U (D.group g):=by
    intro g
    apply colbank_of_transpose_rowbank T.U (D.group g) a
    exact group_V_rowbank hT.reverse.rotate hs ha hC3 hC D g (other g) (other_ne g)
  have hV:∀g i,i∈C.group g → leftApply r (T.V i)≠0∧leftApply r (T.V i)∈K∙C.normal g:=by
    intro g i hi
    rw [leftApply_eq_vecMul]
    exact ⟨C.rowNonzero g i hi,C.rowLine g i hi⟩
  have hW:∀g i,i∈D.group g→(T.W i).mulVec a≠0∧(T.W i).mulVec a∈K∙D.normal g:=by
    intro g i hi
    rw [←transpose_rightCol T a i]
    exact ⟨D.rowNonzero g i hi,D.rowLine g i hi⟩
  have hKnown:∀i,i∉C.group 0∪C.group 1 → leftApply r (T.V i)=0∨(T.W i).mulVec a=0∨T.U i∈K∙Matrix.vecMulVec a r:=by
    intro i hi
    by_cases hI:i∈IB
    · left;rw [leftApply_eq_vecMul];exact hB i hI
    · by_cases hJ:i∈IC
      · right;left;rw [←transpose_rightCol T a i];exact hC i hJ
      · right;right
        have hiB:i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t r):=by
          by_contra hn;exact hi ((C.exterior i).mpr ⟨hI,hn⟩)
        have hiC:i∈activeSlice T.reverse.rotate (Matrix.vecMulVec s a):=by
          by_contra hn;exact hi (he.symm ▸ (D.exterior i).mpr ⟨hJ,hn⟩)
        have hrow:T.U i∈rowOnlyBank (K∙r):=rankOne_support3_transpose_bank hT.rotate.rotate t r ht hr (by simp) hB3 i hiB
        have hcol:T.U i∈pointBank a:=rankOne_support3_transpose_bank hT.reverse.rotate s a hs ha (by simp) hC3 i hiC
        exact in_two_pointBanks a r ha (T.U i) hcol hrow
  exact matched_point_saturation_impossible hT hI r a hr ha C.group D.group he C.groupCard D.groupCard C.groupDisjoint D.groupDisjoint
    hGdim hGli hHli hGrow hHcol C.normal D.normal C.normalNonzero D.normalNonzero C.normalDistinct D.normalDistinct hV hW hKnown

#print axioms point_double_split_impossible
end M3High222
