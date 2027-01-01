import RegularI5PureFrameProfile
import RegularI5PureEvalPlane
import RegularI5SingleMomentRankTwo
import RegularI5SingleMomentRankOne
import RegularI5ExactSeven
import RegularQ5L4Terminal
/-! In the exact projected rank-six profile, one nonzero old
station-annihilator moment has a lift. Its lift lies in the common
relation line by the pure group's rank-two evaluation. A nonzero
lift forces the fixed thin-eight contradiction, and a zero lift
is proportional to the special physical direction. Consequently
the special rank-one tester lives on the first input zero set,
which has at most seven labels. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

open Classical in
theorem RegularResponseRows.semi_fzero_rank_one_support_in_zero_set
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (R:FixedI5R2Q5Source c 2)
    (hOrig:R.low.wg=restrictedSecondWord T eta (regularOutside T eta (unitVec 2)) z)
    (hi:Fintype.card I=21) (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (hGen:FixedI5MomentGeneric T eta R.a (unitVec 2) (regularOutside T eta (unitVec 2))ᶜ)
    (hEvalGen:RegularEvalMax T eta)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta)
    (hNZ:∀ i,(T.U i).mulVec eta≠0)
    (rel:RegularCommonRowRelation T eta (regularOutside T eta (unitVec 2)) R.low.hB R.low.wf R.low.wg c.f)
    (hu2:rel.u 2=0)
    (P:SemiFzeroPureData c (regularOutside T eta (unitVec 2)))
    (hF:dotProduct c.f R.theta=0)
    (hL:Module.finrank K ((partialSecondSpanMap T eta (regularOutside T eta (unitVec 2))).range.map (responseDropPair semiAxes R.low.wf R.low.wg))=6)
    (hR2:1≤Module.finrank K ((pairDropRows semiAxes).comp (partialProbePairAt T eta (regularOutside T eta (unitVec 2)) R.low.hB R.low.wf R.low.wg R.theta)).range):
    let G:=regularOutside T eta (unitVec 2)
    let k:=unitVec (K:=K) 2
    let Z:=regularMaskZeroSet T eta G rel.u
    let S:=activeSlice T.rotate (Matrix.vecMulVec R.theta k)
    S⊆Z∧5≤S.card∧Z.card≤7:=by
  classical
  let G:=regularOutside T eta (unitVec 2)
  let k:=unitVec (K:=K) 2
  let v:= (T.V (P.FR.e P.j0)).mulVec k
  let J:=semiRightGroup T G v
  let F:=inactiveLiteralLabels T G k
  let Z:=regularMaskZeroSet T eta G rel.u
  let S:=activeSlice T.rotate (Matrix.vecMulVec R.theta k)
  have hk:k≠0:=unitVec_nonzero 2
  have ht:R.theta≠0:=fun he=>R.htheta (he ▸ Submodule.zero_mem _)
  have hJG:J⊆G:=fun i hi=>((mem_semiRightGroup T G v i).mp hi).1
  have hExt(i:I)(hi:i∈G):Matrix.vecMul k (T.U i)≠0:=by
    intro hz
    exact R.low.hmask i hi (by rw [T.maskLin_dot,Matrix.dotProduct_mulVec,hz,zero_dotProduct])
  have hJ0:=commonZeroLabels_eval_ray T eta rel.u rel.v k rel.hu rel.hv G R.low.hmask R.hcap
  have hCover:=c.semi_fzero_zero_set_covered heta G R.low.hB R.low.wf R.low.wg R.low.hf R.low.hg rel (P.FR.e P.j0) P.hF P.hG R.low.hmask R.a R.hgen
  have hZ7:Z.card≤7:=by
    have hh:=Finset.card_le_card hCover
    change Z.card≤((J∪F)∪commonZeroLabels T eta G rel.u rel.v).card at hh
    have hu:=Finset.card_union_le (J∪F) (commonZeroLabels T eta G rel.u rel.v)
    have hJF:(J∪F).card=4:=P.hJ
    omega
  have hEval:=group_eval_not_single_ray_of_exterior_rank_one T J eta k hdir hNZ (fun i hi=>hExt i (hJG hi)) P.hU P.hP.le
  obtain ⟨hJU,hBeta⟩:=c.semi_pure_group_word_masks G R.low.hB R.low.wf R.low.wg R.low.hf R.low.hg rel v P.hF P.hG R.low.hmask
  have hAll:=fixed_I5_ann_alpha_zero T G R.a k R.p R.theta R.ha hk R.hp R.hka R.hpa R.hU R.hA
  have hE:=exact_extra_moment_mem_of_ann h eta R.a k R.theta c.f G R.low.hB R.low.wf R.low.wg rel R.low.hframe hF hAll
  have hCov:∀ j:Fin 3,j=2∨∃ i:Fin 2,semiAxes i=j:=by intro j;fin_cases j;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩;exact Or.inl rfl
  have hax:∀ j:Fin 2,semiAxes j≠2:=by intro j;fin_cases j <;>decide
  have hR:=c.projected_bank_loss_exact_six G R.low.hB semiAxes 2 hCov hax R.low.wf R.low.wg R.low.hf R.low.hg R.low.hframe R.low.hzero
  rw [hL] at hR
  obtain ⟨w,t,hw,hwa,hOld⟩:=one_extra_moment_has_old_lift h eta R.a k R.theta rel.u R.ha G R.hg R.low.hB R.low.hzero R.low.hmask R.low.hM hE (by omega)
  have hLine:=old_moment_lift_in_relation_line T G J hJG eta rel.u k R.theta w t rel.hu R.low.hmask hJU hEval hNZ hOld
  have ht0:t=0:=by
    by_contra ht0
    obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hLine
    have hb0:b≠0:=fun hz=>ht0 (by rw [←hb,hz,zero_smul])
    rw [←hb] at hOld
    have hK:=fixed_I5_inner_kernel_line T G R.a k R.p R.theta R.ha hk R.hp R.hka R.hpa ht R.hU R.hA
      R.extras.e R.extras.f R.extras.heG R.extras.hfG R.hRowE R.hRowInd
    have hRow:=single_old_moment_rowmap_in_thin_bank T eta R.a k R.theta rel.u w ht hwa b hb0 G R.low.hmask hOld hK hGen
    by_cases hRank:2≤Module.finrank K (retainedRowProbe T (G.filter (fun i=>T.maskLin eta rel.u i≠0)) k).range
    · exact single_old_moment_rank_two_impossible h eta R.a k R.theta rel.u hk ht G R.hU hK (by change Z.card≤8;omega) hRow hRank
    · exact single_old_moment_rank_one_impossible h hi eta k rel.u hk rel.hu G R.hg R.low.hmask R.hU R.hplane R.hcap hNZ hEvalGen (by omega)
  have hOld0:∀ i∈G,T.maskLin eta rel.u i*T.alpha (Matrix.vecMulVec R.theta w) i=0:=by
    intro i hi
    simpa [ht0] using hOld i hi
  have hwK:=c.semi_zero_old_moment_special heta he G R.theta rel.u w ht rel.hu hu2 (hAll w hwa) hOld0
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hwK
  have hb0:b≠0:=fun he=>hw (by rw [←hb,he,zero_smul])
  have hSup(i:I)(hi:i∈S):i∈G:=by
    by_contra hn
    apply (Finset.mem_filter.mp hi).2
    change T.alpha (Matrix.vecMulVec R.theta k) i=0
    rw [alpha_outer_eval,R.hU i hn,zero_dotProduct]
  have hZ:S⊆Z:=by
    intro i hi
    have hh:=hOld0 i (hSup i hi)
    rw [←hb,Matrix.vecMulVec_smul,←MatrixTape.alphaLin_apply,map_smul,Pi.smul_apply,smul_eq_mul,MatrixTape.alphaLin_apply] at hh
    have hA0:T.alpha (Matrix.vecMulVec R.theta k) i≠0:=(Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨hSup i hi,(mul_eq_zero.mp hh).resolve_right (mul_ne_zero hb0 hA0)⟩
  let Q:=(pairDropRows semiAxes).comp (partialProbePairAt T eta G R.low.hB R.low.wf R.low.wg R.theta)
  change 1≤Module.finrank K Q.range at hR2
  have hQ:Q.range≠⊥:=by intro he;rw [he,finrank_bot] at hR2;omega
  obtain ⟨M,hM,hM0⟩:=(Submodule.ne_bot_iff _).mp hQ
  obtain ⟨u,hu⟩:=hM
  have hUf:(PartialRep T eta G R.low.hB u R.low.wf).val.mulVec R.theta≠0:=by
    intro hz
    apply hM0
    rw [←hu]
    change pairDropRows semiAxes (partialProbePairAt T eta G R.low.hB R.low.wf R.low.wg R.theta u)=0
    rw [partialProbePairAt_projected_apply]
    ext p q
    fin_cases q
    · change ((PartialRep T eta G R.low.hB u R.low.wf).val.mulVec R.theta) (semiAxes p)=0
      rw [hz];rfl
    · change ((PartialRep T eta G R.low.hB u R.low.wg).val.mulVec R.theta) (semiAxes p)=0
      rw [hOrig]
      change ((PartialRep T eta G R.low.hB u ⟨supportRestrict G z.val,partialSecondConductor_restrict T eta G z⟩).val.mulVec R.theta) (semiAxes p)=0
      rw [partialRep_restrict_original_word h,c.hform,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,hF,op_smul_eq_smul,zero_smul,zero_add,rankOneDiagonalUnit_mulVec]
      fin_cases p <;>simp [semiAxes,unitVec,Pi.single_apply]
  have h5:=fzero_opposite_support_ge_five h hi.le eta R.theta k c.f ht hk hF G R.low.hB R.low.wf R.low.hf R.low.hmask (hAll k R.hka) u hUf
  exact ⟨hZ,h5,hZ7⟩

#print axioms RegularResponseRows.semi_fzero_rank_one_support_in_zero_set
end M3Atoms
