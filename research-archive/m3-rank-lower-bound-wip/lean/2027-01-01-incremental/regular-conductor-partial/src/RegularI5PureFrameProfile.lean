import RegularI5PureBasisWidth
import RegularI5PureGroupUnified
import RegularI5PureMaskGroups
import RegularI5FixedLowResidual
/-! Full extraction of the unique pure right class from the rank-six
semisimple projected bank. The numerical profile is independent
of the rank of the projected normal and includes the possible
inactive literal label. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

structure SemiFzeroPureData
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit) (G:Finset I) where
  FR:SemiHalfGroupFrame c G
  j0:Fin 3
  j1:Fin 3
  j2:Fin 3
  h1:j1≠j0
  h2:j2≠j0
  hDist:(T.V (FR.e j2)).mulVec (unitVec 2)∉K∙(T.V (FR.e j1)).mulVec (unitVec 2)
  hF:dotProduct c.f ((T.V (FR.e j0)).mulVec (unitVec 2))≠0
  hG:dotProduct c.g ((T.V (FR.e j0)).mulVec (unitVec 2))=0
  hD:Module.finrank K (literalDMap T G semiAxes (unitVec 2)).range=6
  hJ:(semiRightGroup T G ((T.V (FR.e j0)).mulVec (unitVec 2))∪inactiveLiteralLabels T G (unitVec 2)).card=4
  hU:2≤Module.finrank K (labelSpan (K:=K) T.U (semiRightGroup T G ((T.V (FR.e j0)).mulVec (unitVec 2))))
  hP:Module.finrank K ((labelSpan (K:=K) T.U (semiRightGroup T G ((T.V (FR.e j0)).mulVec (unitVec 2)))).map (leftApply (Q:=Fin 3) (unitVec 2)))=1
  hA:Module.finrank K (retainedAlphaSupport T G (semiRightGroup T G ((T.V (FR.e j0)).mulVec (unitVec 2))∪inactiveLiteralLabels T G (unitVec 2)))=1

theorem RegularResponseRows.semi_fzero_pure_frame_profile
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (R:FixedI5R2Q5Source c 2)
    (hOrig:R.low.wg=restrictedSecondWord T eta (regularOutside T eta (unitVec 2)) z)
    (hm:AtomMaximal T) (hi:Fintype.card I≤21) (hAtoms:(cAtoms T).card≤1) (heta:eta≠0)
    (rel:RegularCommonRowRelation T eta (regularOutside T eta (unitVec 2)) R.low.hB R.low.wf R.low.wg c.f)
    (hF:dotProduct c.f R.theta=0)
    (hRank:Module.finrank K (((partialSecondSpanMap T eta (regularOutside T eta (unitVec 2))).range.map (responseDropPair semiAxes R.low.wf R.low.wg)).map (projectedPairEval R.a))=2)
    (hL:Module.finrank K ((partialSecondSpanMap T eta (regularOutside T eta (unitVec 2))).range.map (responseDropPair semiAxes R.low.wf R.low.wg))=6)
    (hR2:1≤Module.finrank K ((pairDropRows semiAxes).comp (partialProbePairAt T eta (regularOutside T eta (unitVec 2)) R.low.hB R.low.wf R.low.wg R.theta)).range):
    Nonempty (SemiFzeroPureData c (regularOutside T eta (unitVec 2))) :=by
  classical
  let G:=regularOutside T eta (unitVec 2)
  let k:=unitVec (K:=K) 2
  let wf:=R.low.wf
  let wg:=R.low.wg
  let B:=R.low.hB
  let D:=(literalDMap T G semiAxes k).range
  let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg)
  let D0:=D⊓(semiHalfProject (K:=K) (R:=Fin 3)).ker
  change Module.finrank K L=6 at hL
  have hk:k≠0:=unitVec_nonzero 2
  have ha:R.a 2=0:=by simpa [k,unitVec,single_dotProduct] using R.hka
  have hs:=semi_station_left_axis_zero h G R.a R.s R.ha R.hs R.h3 R.hsub R.low.hV
  have haxes:∀ j,k (semiAxes j)=0:=by intro j;fin_cases j <;>simp [k,unitVec,semiAxes,Pi.single_apply]
  have hExt(i:I)(hi:i∈G):Matrix.vecMul k (T.U i)≠0:=by
    intro hz
    exact R.low.hmask i hi (by rw [T.maskLin_dot,Matrix.dotProduct_mulVec,hz,zero_dotProduct])
  have hAD:=retained_alpha_literalD_kernel h G semiAxes k haxes R.low.hV
  have hAi:=retainedAlpha_injective_of_omitted_V_kernel h G k hk R.low.hV
  have hAD9:9≤Module.finrank K (literalDMap T G semiAxes k).ker:=by
    have hh:=Submodule.finrank_mono hAD
    rw [LinearMap.finrank_range_of_inj hAi,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at hh
    exact hh
  have hd:Module.finrank K D≤7:=by
    have hh:=(literalDMap T G semiAxes k).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,R.hg] at hh
    change Module.finrank K D+_=_ at hh
    omega
  have he:D.map (literalRightProbeMap c.f c.g)=L:=c.literal_right_projection_bank G B semiAxes k wf wg R.low.hf R.low.hg R.low.hmask
  have hD6:6≤Module.finrank K D:=by
    have hh:=Submodule.finrank_map_le (literalRightProbeMap c.f c.g) D
    rw [he,hL] at hh
    exact hh
  have hZ:=I5_literal_inactive_budget h G R.hg k hk semiAxes haxes R.low.hV hD6
  change Module.finrank K D+(inactiveLiteralLabels T G k).card≤7 at hZ
  have hZ1:(inactiveLiteralLabels T G k).card≤1:=by omega
  have hLeft:=I5_active_binary_left_dim_three h hi hAtoms G R.hG R.a R.s R.ha R.hs ha hs R.h3 R.hsub hZ1
  have hHalf0:=c.semi_half_project_rank_le_three G B wf wg R.low.hf R.low.hg R.low.hframe R.hU R.hl (by omega:Module.finrank K L≤6)
  have hHalf:=c.semi_half_literal_projection_rank G B wf wg R.low.hf R.low.hg R.low.hmask hHalf0
  obtain ⟨FR⟩:=c.semi_half_group_frame G R.a heta R.hgen hLeft hHalf
  obtain ⟨j0,hG0,hF0,x,hx,hPure,hK⟩:=c.semi_fzero_pure_half_direction G B wf wg R.low.hf R.low.hg hOrig R.low.hmask FR R.a R.p R.theta R.hp R.hpa ha hF R.hA hR2
  let v:Fin 3→K:=(T.V (FR.e j0)).mulVec k
  let J:=semiRightGroup T G v
  have hv:v≠0:=FR.hV j0
  have hJG:J⊆G:=fun i hi=>(mem_semiRightGroup T G v i).mp hi |>.1
  have hDir(i:I)(hi:i∈J):(T.V i).mulVec k∈K∙v:=((mem_semiRightGroup T G v i).mp hi).2.2
  have hNZ(i:I)(hi:i∈J):(T.V i).mulVec k≠0:=((mem_semiRightGroup T G v i).mp hi).2.1
  obtain ⟨l,hl,lLine⟩:=semi_station_left_common_line T G R.a R.s ha R.hs hs R.hsub
  have hLine(j:Fin 3):semiStationLeft R.a (T.W (FR.e j))∈K∙l:=lLine _ (FR.hG j)
  have hRank':2≤Module.finrank K (selectorDyadMap (fun j=>semiStationLeft R.a (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec k))).range:=by
    rw [←FR.station_eval_dyad_range B wf wg R.low.hf R.low.hg R.low.hmask R.a ha,hRank]
  obtain ⟨F,hFCard⟩:=FR.right_group_frame j0
  have hF2:F.d≤2:=hFCard.symm ▸ FR.pure_width_le_two R.a l hLine hRank' j0
  have hCross:=c.semi_half_cross_exact G B wf wg R.low.hf R.low.hg R.low.hframe R.low.hmask R.hU R.hl FR hd hL
  let R1:=(partialSecondResponseSpace T eta G B).map (projectedResponsePair semiAxes wf wg)
  have hCov:∀ j:Fin 3,j=2∨∃ i:Fin 2,semiAxes i=j:=by intro j;fin_cases j;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩;exact Or.inl rfl
  have hax:∀ j:Fin 2,semiAxes j≠2:=by intro j;fin_cases j <;>decide
  have hR1:Module.finrank K R1=3:=c.projected_response_rank_exact_three G B semiAxes 2 hCov hax wf wg R.low.hf R.low.hg R.low.hframe R.hl
  have hCol:R1.map binarySecondColumn=⊤:=by
    unfold R1 wg
    rw [hOrig]
    exact c.semi_response_second_column_full G B wf
  have hFib:Module.finrank K ((D0.map semiCrossPart).comap (outerRightLin v))≤1:=
    pure_right_fibre_le_one_from_second_column (D0.map semiCrossPart) c.f c.g v hF0 hG0
      (by rw [hCross];exact hR1) (by rw [hCross];exact hCol)
  have hDJ:=literal_group_rank_le_half_plus_fibre T G J hJG v hv hDir F.d F.hHalf hFib
  obtain ⟨hJU,hBeta⟩:=c.semi_pure_group_word_masks G B wf wg R.low.hf R.low.hg rel v hF0 hG0 R.low.hmask
  obtain ⟨hd6,hd1,hJ4,hU,hP,hA⟩:=I5_pure_group_unified_profile hm hi hAtoms G J R.hG R.hg hJG
    R.a R.s k v c.f rel.u rel.v R.ha R.hs hk hv hF0 rel.hu rel.hv R.h3 R.hsub R.low.hV R.hU hDir hNZ hExt
    (fun i hi hv=>(hBeta i hi hv).1) (fun i hi hv=>(hBeta i hi hv).2)
    F.d ⟨F.hd.1,hF2⟩ F.C F.e F.hC F.hOff F.hDelta semiAxes haxes hD6 hDJ
  have hOne:(Finset.univ.filter (fun j:Fin 3=> (T.V (FR.e j)).mulVec k∈K∙v)).card=1:=hFCard.symm.trans hd1
  obtain ⟨j1,j2,h1,h2,hDist⟩:=FR.single_pure_other_directions R.a ha heta R.hgen l hLine hRank' j0 hF0 hG0 hOne x hx hPure hK
  exact ⟨⟨FR,j0,j1,j2,h1,h2,hDist,hF0,hG0,hd6,hJ4,hU,hP,hA⟩⟩

#print axioms RegularResponseRows.semi_fzero_pure_frame_profile
end M3Atoms
