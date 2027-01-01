import RegularI5PureOldSupport
import RegularI5OtherGroups
/-! The pure group's exterior row bank is one-dimensional and
nonzero on every member. A rank-one special tester is therefore
either zero on the whole group or active on it all. The latter is
forced by its support at least five and the at-most-four remaining
zero-set labels. Exact seven-label saturation closes the station
projection by two disjoint other groups. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

open Classical in
theorem RegularResponseRows.semi_fzero_pure_seven_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (R:FixedI5R2Q5Source c 2)
    (hm:AtomMaximal T) (hi:Fintype.card I≤21) (hAtoms:(cAtoms T).card≤1) (heta:eta≠0)
    (rel:RegularCommonRowRelation T eta (regularOutside T eta (unitVec 2)) R.low.hB R.low.wf R.low.wg c.f)
    (P:SemiFzeroPureData c (regularOutside T eta (unitVec 2)))
    (hF:dotProduct c.f R.theta=0)
    (hSup:let G:=regularOutside T eta (unitVec 2)
      let k:=unitVec (K:=K) 2
      let Z:=regularMaskZeroSet T eta G rel.u
      let S:=activeSlice T.rotate (Matrix.vecMulVec R.theta k)
      S⊆Z∧5≤S.card∧Z.card≤7):False:=by
  classical
  let G:=regularOutside T eta (unitVec 2)
  let k:=unitVec (K:=K) 2
  let v:=(T.V (P.FR.e P.j0)).mulVec k
  let J:=semiRightGroup T G v
  let F:=inactiveLiteralLabels T G k
  let Z:=regularMaskZeroSet T eta G rel.u
  let S:=activeSlice T.rotate (Matrix.vecMulVec R.theta k)
  let j0:=P.FR.e P.j0
  have hk:k≠0:=unitVec_nonzero 2
  have ht:R.theta≠0:=fun he=>R.htheta (he ▸ Submodule.zero_mem _)
  have hv:v≠0:=P.FR.hV P.j0
  have vTheta:v∉K∙R.theta:=by
    intro he
    obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp he
    apply P.hF
    change dotProduct c.f v=0
    rw [←hb,dotProduct_smul,hF,smul_zero]
  have hJG:J⊆G:=fun i hi=>((mem_semiRightGroup T G v i).mp hi).1
  have hFZ:F⊆G:=by unfold F inactiveLiteralLabels;exact Finset.filter_subset _ _
  have hDir(i:I)(hi:i∈J):(T.V i).mulVec k∈K∙v:=((mem_semiRightGroup T G v i).mp hi).2.2
  have hNZ(i:I)(hi:i∈J):(T.V i).mulVec k≠0:=((mem_semiRightGroup T G v i).mp hi).2.1
  have hExt(i:I)(hi:i∈G):Matrix.vecMul k (T.U i)≠0:=by
    intro hz
    exact R.low.hmask i hi (by rw [T.maskLin_dot,Matrix.dotProduct_mulVec,hz,zero_dotProduct])
  have hj0:j0∈J:=(mem_semiRightGroup T G v j0).mpr ⟨P.FR.hG P.j0,hv,Submodule.mem_span_singleton_self _⟩
  have hCover:=c.semi_fzero_zero_set_covered heta G R.low.hB R.low.wf R.low.wg R.low.hf R.low.hg rel j0 P.hF P.hG R.low.hmask R.a R.hgen
  have hJ0:=commonZeroLabels_eval_ray T eta rel.u rel.v k rel.hu rel.hv G R.low.hmask R.hcap
  have hZ1:F.card≤1:=by
    have hh:=I5_literal_inactive_budget h G R.hg k hk semiAxes
      (by intro j;fin_cases j <;>simp [k,unitVec,semiAxes,Pi.single_apply]) R.low.hV (by rw [P.hD])
    have hD:=P.hD
    change Module.finrank K (literalDMap T G semiAxes k).range=6 at hD
    change Module.finrank K (literalDMap T G semiAxes k).range+F.card≤7 at hh
    omega
  have hUdim:Module.finrank K ((labelSpan (K:=K) T.U J).map (leftApply (Q:=Fin 3) k))=1:=P.hP
  let p:=Matrix.vecMul k (T.U j0)
  have hp:p≠0:=hExt j0 (hJG hj0)
  have hpMem:p∈(labelSpan (K:=K) T.U J).map (leftApply (Q:=Fin 3) k):=
    ⟨T.U j0,Submodule.subset_span ⟨⟨j0,hj0⟩,rfl⟩,leftApply_eq_vecMul k (T.U j0)⟩
  have hP:K∙p=(labelSpan (K:=K) T.U J).map (leftApply (Q:=Fin 3) k):=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hpMem)
      (by rw [finrank_span_singleton hp,hUdim])
  have hRow(i:I)(hi:i∈J):Matrix.vecMul k (T.U i)∈K∙p:=hP.symm ▸
    (show Matrix.vecMul k (T.U i)∈(labelSpan (K:=K) T.U J).map (leftApply (Q:=Fin 3) k) from
      ⟨T.U i,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩,leftApply_eq_vecMul k (T.U i)⟩)
  have hpt:dotProduct p R.theta≠0:=by
    intro hz
    have hJkill(i:I)(hi:i∈J):T.alpha (Matrix.vecMulVec R.theta k) i=0:=by
      obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp (hRow i hi)
      rw [alpha_outer_eval,←hb,smul_dotProduct,hz,smul_zero]
    have hSsmall:S⊆F∪commonZeroLabels T eta G rel.u rel.v:=by
      intro i hi
      have hh:=hCover (hSup.1 hi)
      rcases Finset.mem_union.mp hh with hJF|hJ0
      · rcases Finset.mem_union.mp hJF with hJ|hF
        · exact False.elim ((Finset.mem_filter.mp hi).2 (hJkill i hJ))
        · exact Finset.mem_union_left _ hF
      · exact Finset.mem_union_right _ hJ0
    have hh:=Finset.card_le_card hSsmall
    have hcard:=Finset.card_union_le F (commonZeroLabels T eta G rel.u rel.v)
    have hS5:5≤S.card:=hSup.2.1
    omega
  have hJA:J⊆S:=by
    intro i hi
    obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp (hRow i hi)
    have hb0:b≠0:=fun hz=>hExt i (hJG hi) (by rw [←hb,hz,zero_smul])
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change T.alpha (Matrix.vecMulVec R.theta k) i≠0
    rw [alpha_outer_eval,←hb,smul_dotProduct,smul_eq_mul]
    exact mul_ne_zero hb0 hpt
  obtain ⟨hu,hBeta⟩:=c.semi_pure_group_word_masks G R.low.hB R.low.wf R.low.wg R.low.hf R.low.hg rel v P.hF P.hG R.low.hmask
  obtain ⟨w,hw,hW⟩:=I5_pure_group_has_W_line h G J hJG k v c.f rel.u hk hv P.hF rel.hu R.low.hV R.hU hDir
    (fun i hi hv=>(hBeta i hi hv).1) P.hA
  have hBinary:semiHalfLeft (T.W j0)≠0:=by
    intro he
    have hh:=P.FR.hp P.j0 P.j0
    rw [show semiHalfLeft (T.W (P.FR.e P.j0))=0 from he,dotProduct_zero,if_pos rfl] at hh
    exact zero_ne_one hh
  have hS7:S.card≤7:=(Finset.card_le_card hSup.1).trans hSup.2.2
  obtain ⟨hS,hV,hW5,hWEq,hWline⟩:=fzero_seven_bank_exact h hi R.theta w v ht hw vTheta J hJA j0 hj0 hBinary (hDir j0 hj0) (hNZ j0 hj0) hW hS7
  have hEq:S=(J∪F)∪commonZeroLabels T eta G rel.u rel.v:=by
    have hSub:S⊆(J∪F)∪commonZeroLabels T eta G rel.u rel.v:=hSup.1.trans hCover
    apply Finset.eq_of_subset_of_card_le hSub
    have hh:=Finset.card_union_le (J∪F) (commonZeroLabels T eta G rel.u rel.v)
    have hJF:(J∪F).card=4:=P.hJ
    change S.card=7 at hS
    omega
  have hIn(i:I)(hi:i∈G)(hz:(T.V i).mulVec k=0):i∈S:=by
    rw [hEq]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hz⟩))
  have hPoint:rowOnlyBank (K∙k)≤labelSpan (K:=K) T.W S:=by
    rw [hWEq]
    exact le_sup_left.trans le_sup_left
  exact c.semi_fzero_final_groups_isolation P.FR hm hi hAtoms R.hG R.hg R.a R.s R.ha R.hs R.h3 R.hsub
    R.low.hV R.hU hExt S hS (hSup.1.trans (Finset.filter_subset _ _)) hIn P.j0 P.j1 P.j2 P.h1 P.h2 P.hDist
    (hJA hj0) hWline hW5 hPoint

#print axioms RegularResponseRows.semi_fzero_pure_seven_impossible
end M3Atoms
