import RegularI5JordanRankProfile
import RegularI5JordanHalfCrossFibre
import RegularI5JordanPureBasisWidth
import RegularI5AbstractGroupProfile
import RegularI5NativeGroupMass
import RegularI5PureEvalPlane
import RegularI5KernelPairOpen
import RegularI5ThinMomentLine
/-! Genuine Jordan I5 R2/q5 f(theta)=0 closure, including a possible
inactive retained V evaluation. The true e1 response supplies the
pure-group test mass. The lifted old moment then contradicts the
empty common-zero set. No semisimple seven-label terminal is needed. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.jordan_I5_R2_q5_fzero_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (R:FixedI5R2Q5Source c 0)
    (hOrig:R.low.wf=restrictedSecondWord T eta (regularOutside T eta (unitVec 0)) z)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (hNZ:∀ i,(T.U i).mulVec eta≠0)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta)
    (hPair:FixedI5KernelPairGeneric T eta R.a (unitVec 0) (regularOutside T eta (unitVec 0))ᶜ)
    (hF:dotProduct c.f R.theta=0):False:=by
  classical
  let G:=regularOutside T eta (unitVec 0)
  let k:=unitVec (K:=K) 0
  let wf:=R.low.wf
  let wg:=R.low.wg
  let B:=R.low.hB
  let D:=(literalDMap T G jordanAxes k).range
  let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes wf wg)
  let D0:=D⊓(jordanHalfProject (K:=K) (R:=Fin 3)).ker
  have hk:k≠0:=unitVec_nonzero 0
  have ha:R.a 0=0:=by simpa [k,unitVec,single_dotProduct] using R.hka
  have hs:=jordan_station_left_axis_zero h G R.a R.s R.ha R.hs R.h3 R.hsub R.low.hV
  have haxes:∀ j,k (jordanAxes j)=0:=by intro j;fin_cases j <;>simp [k,unitVec,jordanAxes,Pi.single_apply]
  have hCov:∀ j:Fin 3,j=0∨∃ i:Fin 2,jordanAxes i=j:=by intro j;fin_cases j;exact Or.inl rfl;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩
  have hax:∀ j:Fin 2,jordanAxes j≠0:=by intro j;fin_cases j <;>decide
  obtain ⟨hRank,hCases⟩:=c.jordan_I5_R2_q5_rank_profile R hOrig heta he
  obtain ⟨_,hL,hR2⟩:=hCases.resolve_right (fun hh=>hh.1 hF)
  change Module.finrank K L=6 at hL
  change Module.finrank K ((pairDropRows jordanAxes).comp (partialProbePairAt T eta G B wf wg R.theta)).range=1 at hR2
  obtain ⟨rel,hu,hv⟩:∃ rel:RegularCommonRowRelation T eta G B wg wf c.f,rel.u 1=0∧rel.v 1=0:=by
    rw [show wf=restrictedSecondWord T eta G z from hOrig]
    exact c.jordan_selected_common_row_relation heta he G B R.low.hmask0 wg R.low.hg R.low.hzero R.low.hInj R.hq
  have hExt(i:I)(hi:i∈G):Matrix.vecMul k (T.U i)≠0:=by
    intro hz
    exact R.low.hmask i hi (by rw [T.maskLin_dot,Matrix.dotProduct_mulVec,hz,zero_dotProduct])
  have hAD:=retained_alpha_literalD_kernel h G jordanAxes k haxes R.low.hV
  have hAi:=retainedAlpha_injective_of_omitted_V_kernel h G k hk R.low.hV
  have hAD9:9≤Module.finrank K (literalDMap T G jordanAxes k).ker:=by
    have hh:=Submodule.finrank_mono hAD
    rw [LinearMap.finrank_range_of_inj hAi,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at hh
    exact hh
  have hd:Module.finrank K D≤7:=by
    have hh:=(literalDMap T G jordanAxes k).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,R.hg] at hh
    change Module.finrank K D+_=_ at hh
    omega
  have heD:D.map (literalRightProbeMap c.f c.g)=L:=c.literal_right_projection_bank G B jordanAxes k wf wg R.low.hf R.low.hg R.low.hmask
  have hD6:6≤Module.finrank K D:=by
    have hh:=Submodule.finrank_map_le (literalRightProbeMap c.f c.g) D
    rw [heD,hL] at hh
    exact hh
  have hZ:=I5_literal_inactive_budget h G R.hg k hk jordanAxes haxes R.low.hV hD6
  change Module.finrank K D+(inactiveLiteralLabels T G k).card≤7 at hZ
  have hZ1:(inactiveLiteralLabels T G k).card≤1:=by omega
  have hLeft:=I5_jordan_active_binary_left_dim_three h hi.le hAtoms G R.hG R.a R.s R.ha R.hs ha hs R.h3 R.hsub hZ1
  have hHalf0:=c.jordan_half_project_rank_le_three G B wf wg R.low.hf R.low.hg R.low.hframe R.hU R.hl (by omega:Module.finrank K L≤6)
  have hHalf:=c.jordan_half_literal_projection_rank G B wf wg R.low.hf R.low.hg R.low.hmask hHalf0
  obtain ⟨FR⟩:=c.jordan_half_group_frame G R.a heta R.hgen hLeft hHalf
  obtain ⟨j0,hF0,hG0,x,hx,hPure,hK0⟩:=c.jordan_fzero_pure_half_direction G B wf wg R.low.hf R.low.hg hOrig R.low.hmask FR R.a R.p R.theta R.hp R.hpa ha hF R.hA (by rw [hR2])
  let v:Fin 3→K:=(T.V (FR.e j0)).mulVec k
  let J:=jordanRightGroup T G v
  let Z:=inactiveLiteralLabels T G k
  let JZ:=J∪Z
  have hv0:v≠0:=FR.hV j0
  have hJG:J⊆G:=fun i hi=>(mem_jordanRightGroup T G v i).mp hi |>.1
  have hDir(i:I)(hi:i∈J):(T.V i).mulVec k∈K∙v:=((mem_jordanRightGroup T G v i).mp hi).2.2
  have hVNZ(i:I)(hi:i∈J):(T.V i).mulVec k≠0:=((mem_jordanRightGroup T G v i).mp hi).2.1
  obtain ⟨l,hl,lLine⟩:=jordan_station_left_common_line T G R.a R.s ha R.hs hs R.hsub
  have hLine(j:Fin 3):jordanStationLeft R.a (T.W (FR.e j))∈K∙l:=lLine _ (FR.hG j)
  have hRank':2≤Module.finrank K (selectorDyadMap (fun j=>jordanStationLeft R.a (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec k))).range:=by
    rw [←FR.station_eval_dyad_range B wf wg R.low.hf R.low.hg R.low.hmask R.a ha,hRank]
  obtain ⟨F,hFCard⟩:=FR.right_group_frame j0
  have hF2:F.d≤2:=hFCard.symm ▸ FR.pure_width_le_two R.a l hLine hRank' j0
  have hCross:=c.jordan_half_cross_exact G B wf wg R.low.hf R.low.hg R.low.hframe R.low.hmask R.hU R.hl FR hd hL
  let R1:=(partialSecondResponseSpace T eta G B).map (projectedResponsePair jordanAxes wf wg)
  have hR1:Module.finrank K R1=3:=c.projected_response_rank_exact_three G B jordanAxes 0 hCov hax wf wg R.low.hf R.low.hg R.low.hframe R.hl
  have hCol:R1.map binaryFirstColumn=⊤:=by
    unfold R1 wf
    rw [hOrig]
    exact c.jordan_response_first_column_full G B wg
  have hFib:Module.finrank K ((D0.map jordanCrossPart).comap (outerRightLin v))≤1:=
    pure_right_fibre_le_one_from_first_column (D0.map jordanCrossPart) c.f c.g v hF0 hG0
      (by rw [hCross];exact hR1) (by rw [hCross];exact hCol)
  have hDJ:=jordan_literal_group_rank_le_half_plus_fibre T G J hJG v hv0 hDir F.d F.hHalf hFib
  have hTheta:R.theta≠0:=fun hz=>R.htheta (hz ▸ Submodule.zero_mem _)
  have hGTheta:dotProduct c.g R.theta≠0:=by
    intro hz
    apply R.htheta
    rw [←c.project_ker heta]
    apply LinearMap.mem_ker.mpr
    funext j
    fin_cases j
    · exact hF
    · exact hz
  have hKernel:=fixed_I5_inner_kernel_line T G R.a k R.p R.theta R.ha hk R.hp R.hka R.hpa hTheta R.hU R.hA
    R.extras.e R.extras.f R.extras.heG R.extras.hfG R.hRowE R.hRowInd
  have hVtheta:v∈K∙R.theta:=by
    apply c.projective_lift_of_avoidance heta
    · have hh:=hPair (FR.e j0)
      rw [hKernel,sup_comm] at hh
      exact hh
    · refine Submodule.mem_span_singleton.mpr ⟨dotProduct c.g v/dotProduct c.g R.theta,?_⟩
      funext j
      fin_cases j
      · change _*dotProduct c.f R.theta=dotProduct c.f v
        rw [hF,hF0,mul_zero]
      · change _*dotProduct c.g R.theta=dotProduct c.g v
        field_simp [hGTheta]
  have hZg:Z⊆G:=by unfold Z inactiveLiteralLabels;exact Finset.filter_subset _ _
  have hJZ:JZ⊆G:=Finset.union_subset hJG hZg
  have hDirZ(i:I)(hi:i∈JZ):(T.V i).mulVec k∈K∙v:=by
    rcases Finset.mem_union.mp hi with hi|hi
    · exact hDir i hi
    · rw [(Finset.mem_filter.mp hi).2];exact Submodule.zero_mem _
  have hWord0(i:G)(hi:(T.V i.val).mulVec k∈K∙v):wf.val i=0:=by
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hi
    have hh:=partialRep_beta T eta G B k wf i
    rw [R.low.hf,beta_outer_column_eval,←ht,dotProduct_smul,hF0,smul_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (R.low.hmask i.val i.property)
  have hWordNZ(i:G)(hi:(T.V i.val).mulVec k∈K∙v)(hn:(T.V i.val).mulVec k≠0):wg.val i≠0:=by
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hi
    have ht0:t≠0:=fun hz=>hn (by rw [←ht,hz,zero_smul])
    intro hz
    have hh:=partialRep_beta T eta G B k wg i
    rw [R.low.hg,beta_outer_column_eval,←ht,dotProduct_smul,hz,mul_zero,smul_eq_mul] at hh
    exact mul_ne_zero ht0 hG0 hh
  have hJzero(i:I)(hi:i∈J):T.maskLin eta rel.u i=0:=by
    let j:G:=⟨i,hJG hi⟩
    have hh:=common_row_word_relation_at T eta G B wg wf c.f rel j
    rw [hWord0 j (hDir i hi),mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right (hWordNZ j (hDir i hi) (hVNZ i hi))
  have hAll:=fixed_I5_ann_alpha_zero T G R.a k R.p R.theta R.ha hk R.hp R.hka R.hpa R.hU R.hA
  let B1:=(PartialRep T eta G B (unitVec 1) wf).val
  have hBv:B1.mulVec v≠0:=by
    change (PartialRep T eta G B (unitVec 1) R.low.wf).val.mulVec v≠0
    rw [hOrig,c.jordan_true_probe_eval G B v _,hF0,zero_smul,zero_add]
    have h1:(unitVec (K:=K) 1 : Fin 3→K) 1•(unitVec (K:=K) 0 : Fin 3→K)=unitVec 0:=by simp [unitVec]
    rw [h1]
    exact smul_ne_zero (show dotProduct c.g v≠0 from hG0) (unitVec_nonzero (K:=K) 0)
  have hAlpha(r:Fin 3→K)(hr:dotProduct r R.a=0)(i:I)(hi:i∉G):T.alpha (Matrix.vecMulVec v r) i=0:=by
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hVtheta
    rw [←ht,Matrix.smul_vecMulVec]
    change T.alphaLin (_•_) i=0
    rw [map_smul,Pi.smul_apply,MatrixTape.alphaLin_apply,hAll r hr i hi,smul_zero]
  have hBeta(i:I)(hi:i∈JZ):T.beta B1 i=0:=by
    change T.beta (PartialRep T eta G B (unitVec 1) wf).val i=0
    rw [partialRep_beta T eta G B (unitVec 1) wf ⟨i,hJZ hi⟩,hWord0 ⟨i,hJZ hi⟩ (hDirZ i hi),mul_zero]
  have hMass:=retained_pure_group_test_mass h G JZ hJZ R.a k v hk B1 hBv R.low.hV hDirZ hBeta hAlpha
  obtain ⟨hDexact,hd1,hJ4,hU,hP,hMass1⟩:=I5_pure_group_abstract_profile hm hi.le hAtoms G J R.hG R.hg hJG
    R.a R.s k v R.ha R.hs hk hv0 R.h3 R.hsub R.low.hV R.hU hDir hVNZ hExt hMass
    F.d ⟨F.hd.1,hF2⟩ F.C F.e F.hC F.hOff F.hDelta jordanAxes haxes hD6 hDJ
  have hEval:=group_eval_not_single_ray_of_exterior_rank_one T J eta k hdir hNZ
    (fun i hi=>hExt i (hJG hi)) hU (by omega)
  have hFrame':∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wg+y•wf:=by
    intro w
    obtain ⟨x,y,hxy⟩:=R.low.hframe w
    exact ⟨y,x,hxy.trans (add_comm _ _)⟩
  have hE:=exact_extra_moment_mem_of_ann h eta R.a k R.theta c.f G B wg wf rel hFrame' hF hAll
  have hFull:=c.projected_bank_loss_exact_six G B jordanAxes 0 hCov hax wf wg R.low.hf R.low.hg R.low.hframe R.low.hzero
  have hFull12:Module.finrank K (partialSecondSpanMap T eta G).range=12:=by
    change Module.finrank K (partialSecondSpanMap T eta G).range=Module.finrank K L+6 at hFull
    omega
  obtain ⟨r,t,hr,hrA,hLift⟩:=one_extra_moment_has_old_lift h eta R.a k R.theta rel.u R.ha G R.hg B
    R.low.hzero R.low.hmask R.low.hM hE hFull12
  have hLine:=old_moment_lift_in_relation_line T G J hJG eta rel.u k R.theta r t rel.hu R.low.hmask hJzero hEval hNZ hLift
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hLine
  have hJempty:=jordan_relation_common_zero_empty T eta G B wg wf c.f rel hu hv R.low.hmask
  have hBank:=single_common_row_zero_label_native_bank h eta k R.theta c.f G B wg wf rel r t
    (fun i=>hLift i.val i.property) R.low.hmask R.low.hzero (hAll r hrA) d 0
    (by rw [←hd,zero_smul,add_zero]) ((dotProduct c.g R.theta)⁻¹•unitVec 1)
  have hh:=c.jordan_true_fzero_probe G B R.theta hF hGTheta
  change Matrix.vecMulVec ((PartialRep T eta G B ((dotProduct c.g R.theta)⁻¹•unitVec 1) wf).val.mulVec R.theta) r∈
    labelSpan (K:=K) T.W (commonZeroLabels T eta G rel.u rel.v) at hBank
  have hwf:wf=restrictedSecondWord T eta G z:=hOrig
  have hB1ev:(PartialRep T eta G B ((dotProduct c.g R.theta)⁻¹•unitVec 1) wf).val.mulVec R.theta=k:=by
    rw [hwf,hh]
  rw [hB1ev,hJempty] at hBank
  have hBot:labelSpan (K:=K) T.W (∅:Finset I)=⊥:=by unfold labelSpan;simp
  rw [hBot,Submodule.mem_bot] at hBank
  exact outer_row_vec_ne_zero k r hk hr hBank

#print axioms RegularResponseRows.jordan_I5_R2_q5_fzero_impossible
end M3Atoms
