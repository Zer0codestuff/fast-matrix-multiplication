import RegularI5PureGroupUnified
import RankOneSupportSix
/-! Final seven-label support count. First exclude support three
using the nonzero common-inner response (its coefficients vanish
on a three-label reciprocal V pointbank). The exact W/V rank
saturation then excludes six and forces both held banks to rank five. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem fzero_opposite_support_ge_five
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (eta theta k f:Fin 3→K) (hTheta:theta≠0) (hk:k≠0) (hf:dotProduct f theta=0)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (wf:partialSecondConductor T eta G)
    (hPoint:(PartialRep T eta G hB k wf).val=Matrix.vecMulVec k f)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta k) i=0)
    (u:Fin 3→K) (hNZ:(PartialRep T eta G hB u wf).val.mulVec theta≠0):
    5≤(activeSlice T.rotate (Matrix.vecMulVec theta k)).card:=by
  classical
  let A:=Matrix.vecMulVec theta k
  let J:=activeSlice T.rotate A
  have h3:=rankOne_support_mass h.rotate theta k hTheta hk
  rw [Fintype.card_fin] at h3
  have h4:= (noSupportFour_all_actual_fin3 h hi).2.1 theta k hTheta hk
  change 3≤J.card at h3
  change J.card≠4 at h4
  by_contra! hBad
  change J.card<5 at hBad
  have hJ3:J.card=3:=by omega
  have hJ:J⊆G:=by
    intro i hi'
    by_contra hn
    exact (Finset.mem_filter.mp hi').2 (hA i hn)
  have hBank:activeU T.rotate J=pointBank theta:=rankOne_support3_bank h.rotate theta k hTheta hk (by simp) hJ3
  have hV(i:I)(hi:i∈J):(T.V i).mulVec k∈K∙theta:=by
    obtain ⟨r,hr⟩:=pointBank_outer_exists theta (T.V i) (hBank ▸ activeU_mem T.rotate J i hi)
    rw [hr,Matrix.vecMulVec_mulVec,op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hw(i:I)(hi:i∈J):wf.val ⟨i,hJ hi⟩=0:=by
    have hh:=partialRep_beta T eta G hB k wf ⟨i,hJ hi⟩
    rw [hPoint,beta_outer_column_eval] at hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hV i hi)
    rw [←ht,dotProduct_smul,hf,smul_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (hm i (hJ hi))
  let B:=(PartialRep T eta G hB u wf).val
  have hBA:B*A=0:=by
    rw [←h.mul_eq A B]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hj:i∈J
    · change (T.alpha A i*T.beta (PartialRep T eta G hB u wf).val i)•T.W i=0
      rw [partialRep_beta T eta G hB u wf ⟨i,hJ hj⟩,hw i hj,mul_zero,mul_zero,zero_smul]
    · have h0:T.alpha A i=0:=by by_contra hn;exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      rw [h0,zero_mul,zero_smul]
  change B*Matrix.vecMulVec theta k=0 at hBA
  rw [Matrix.mul_vecMulVec] at hBA
  apply hNZ
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hk
  funext p
  have hh:=congrFun (congrFun hBA p) j
  change B.mulVec theta p*k j=0 at hh
  exact (mul_eq_zero.mp hh).resolve_right hj

theorem rankOne_support_at_most_seven_ranks_exact
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (h7:(activeSlice T (Matrix.vecMulVec a r)).card≤7)
    (hU:4≤Module.finrank K (activeU T (activeSlice T (Matrix.vecMulVec a r))))
    (hV:5≤Module.finrank K (activeV T (activeSlice T (Matrix.vecMulVec a r)))):
    (activeSlice T (Matrix.vecMulVec a r)).card=7 ∧
      Module.finrank K (activeU T (activeSlice T (Matrix.vecMulVec a r)))=5∧
      Module.finrank K (activeV T (activeSlice T (Matrix.vecMulVec a r)))=5:=by
  classical
  let G:=activeSlice T (Matrix.vecMulVec a r)
  have hsy:=native_slice_sylvester h (Matrix.vecMulVec a r)
  have hRank:Module.finrank K (Matrix.vecMulVec a r).mulVecLin.range=1:=by rw [outer_range_eq_point a r hr,finrank_span_singleton ha]
  rw [hRank,Fintype.card_fin,mul_one] at hsy
  change Module.finrank K (activeU T G)+Module.finrank K (activeV T G)≤G.card+3 at hsy
  change 4≤Module.finrank K (activeU T G) at hU
  change 5≤Module.finrank K (activeV T G) at hV
  change G.card≤7 at h7
  have hNo:=M3TwoTriangle.no_rankOne_support_six h hi a r ha hr
  change G.card≠6 at hNo
  have hG7:G.card=7:=by omega
  have hEq:activeV T.reverse.rotate G=
      (activeU T G).map (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap:=by
    unfold activeU activeV
    rw [Submodule.map_span]
    congr 1
    ext M
    constructor
    · rintro ⟨i,rfl⟩;exact ⟨T.U i,⟨i,rfl⟩,rfl⟩
    · rintro ⟨M,⟨i,rfl⟩,rfl⟩;exact ⟨i,rfl⟩
  have hRow:rowOnlyBank (K∙a)≤activeV T.reverse.rotate G:=by
    change rowOnlyBank (K∙a)≤activeV T.reverse.rotate (activeSlice T (Matrix.vecMulVec a r))
    rw [←activeSlice_reverse_rotate_outer]
    exact M3TwoTriangle.rankOne_rowBank_le_activeV h.reverse.rotate r a hr
  have hU5:5≤Module.finrank K (activeU T G):=by
    by_contra! hn
    have hdim:Module.finrank K (activeV T.reverse.rotate G)≤4:=by
      rw [hEq,←(Submodule.equivMapOfInjective _ (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective _).finrank_eq]
      omega
    have hc:=exact_fullrow_four_capacity h.reverse.rotate hi a ha _ hRow hdim G
      (fun i hi=>Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    omega
  change G.card=7∧Module.finrank K (activeU T G)=5∧Module.finrank K (activeV T G)=5
  exact ⟨hG7,by omega,by omega⟩

#print axioms fzero_opposite_support_ge_five
#print axioms rankOne_support_at_most_seven_ranks_exact
end M3Atoms
