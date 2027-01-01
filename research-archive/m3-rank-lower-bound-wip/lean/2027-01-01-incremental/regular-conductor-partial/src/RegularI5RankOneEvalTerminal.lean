import RegularI5FixedLowResidual
import RegularI5ThinFourteen
/-! Fixed I5 R2 semisimple rank-one projected station evaluation.
The singular ruling word forces a physical common image. The exact
native response copies and one responder bound a literal row
contraction by one. Inactive factors use the weak fullpoint-four
capacity, independent omitted U labels propagate active rows,
and the exact thin-seven capacity excludes fourteen labels. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_I5_rank_one_eval_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (R:FixedI5R2Q5Source c 2) (hOrig:R.low.wg=restrictedSecondWord T eta (regularOutside T eta (unitVec 2)) z)
    (heta:eta≠0) (hI:Fintype.card I=21) (he:Module.finrank K (T.conductorE eta)=4)
    (ht:Module.finrank K (T.secondZ eta)=1) (hz:z.val≠0)
    (u0:Fin 3→K) (hn:∀ i,T.maskLin eta u0 i=1)
    (hPair:StationPairProbeGeneric T eta R.a (unitVec 2))
    (hRank:let G:=regularOutside T eta (unitVec 2)
      let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes R.low.wf R.low.wg)
      Module.finrank K (L.map (projectedPairEval R.a))≤1)
    (hBudget:let G:=regularOutside T eta (unitVec 2)
      let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes R.low.wf R.low.wg)
      let R1:=(partialSecondResponseSpace T eta G R.low.hB).map (projectedResponsePair semiAxes R.low.wf R.low.wg)
      let R2:=((pairDropRows semiAxes).comp (partialProbePairAt T eta G R.low.hB R.low.wf R.low.wg R.theta)).range
      Module.finrank K L≤Module.finrank K R1+Module.finrank K R2+2):False:=by
  classical
  let G:=regularOutside T eta (unitVec 2)
  let a:=R.a
  let s:=R.s
  let p:=R.p
  let k:=unitVec (K:=K) 2
  let J:=activeSlice T (Matrix.vecMulVec a s)
  let wf:=R.low.wf
  let wg:=R.low.wg
  let hB:=R.low.hB
  let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg)
  let R1:=(partialSecondResponseSpace T eta G hB).map (projectedResponsePair semiAxes wf wg)
  let R2:=((pairDropRows semiAxes).comp (partialProbePairAt T eta G hB wf wg R.theta)).range
  have hk:k≠0:=unitVec_nonzero 2
  have hAxes:∀ j:Fin 2,semiAxes j≠2:=by intro j;fin_cases j <;>decide
  have hCov:∀ j:Fin 3,j=2∨∃ i:Fin 2,semiAxes i=j:=by intro j;fin_cases j;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩;exact Or.inl rfl
  obtain ⟨b0,hb0,hRuling⟩:=projected_eval_rank_one_right_ruling_general T eta a G semiAxes 2 hCov wf wg hRank
  let w:=rulingWord T eta G wf wg b0
  have hw:w≠0:=c.rulingWord_nonzero G hB k hk wf wg R.low.hf R.low.hg b0 hb0
  let t:Fin 2→K:=![b0 1,-b0 0]
  have hwForm:w=t 0•wf+t 1•wg:=by
    simp [w,rulingWord,t,sub_eq_add_neg,neg_smul]
    exact (neg_smul (b0 0) wg).symm
  let r:=t 0•c.f+t 1•c.g
  have hrEta:dotProduct r eta=0:=by simp [r,dotProduct_add,smul_dotProduct,c.hfeta,c.hgeta]
  have hPoint:(PartialRep T eta G hB k w).val=Matrix.vecMulVec k r:=by
    rw [hwForm,map_add,map_smul,map_smul]
    change t 0•(PartialRep T eta G hB k wf).val+t 1•(PartialRep T eta G hB k wg).val=_
    rw [R.low.hf,R.low.hg,show r=t 0•c.f+t 1•c.g from rfl,Matrix.vecMulVec_add,Matrix.vecMulVec_smul,Matrix.vecMulVec_smul]
  have hr0:r≠0:=by
    intro hz'
    apply hw
    apply partialRep_injective_at_mask T eta G hB k R.low.hmask
    apply Subtype.ext
    rw [hPoint,hz',Matrix.vecMulVec_zero,map_zero]
    rfl
  obtain ⟨b,d,hbd,hrecip⟩:=rankOne_support3_reciprocal h a s R.ha R.hs (by simp) R.h3
  obtain ⟨hdir,hpair⟩:=c.station_projective_directions heta R.low.hIgen a s R.hs b d (fun i=>(hbd i).2) hrecip
  have hD(i:J):d i∉K∙eta:=by
    intro hh
    apply hdir i
    apply LinearMap.mem_ker.mp
    rw [c.project_ker heta]
    exact hh
  have hStation(u:Fin 3→K)(j:J):
      (PartialRep T eta G hB u w).val.mulVec (d j)∈(K∙k)⊔(K∙(T.W j.val).mulVec a):=by
    apply station_response_plane_of_station_native a s k R.ha b d (fun i=>(hbd i).1) hrecip
    intro r' hr'
    apply two_extra_station_native h a s k R.ha R.hs G J rfl R.h3 R.hsub
      R.extras.e R.extras.f R.extras.hef R.extras.heJ R.extras.hfJ R.extras.heG R.extras.hfG R.extras.hcover R.hind
    · intro s' hs' i hi
      exact rulingWord_retained_zero T eta G hB a k wf wg b0 hRuling u s' hs' i hi
    · exact hr'
  have hdet:∀ theta,(binaryResponseAt T eta G hB w semiAxes theta).det=0:=by
    apply c.binary_response_station_roots heta G hB w semiAxes k a s
      (by intro j;simp [k,unitVec,Pi.single_apply,hAxes j]) R.h3 d hdir hpair
    intro i q
    exact hStation (unitVec (semiAxes q)) i
  have hRow(u:Fin 3→K)(hu:u 2=0):Matrix.vecMul k (PartialRep T eta G hB u w).val=0:=by
    rw [c.semi_special_compat_rowtwo heta he G hB w r hPoint R.low.hmask0 (R.low.hzero w) u,hu,zero_smul]
  obtain ⟨b',hb',hb2,hImage⟩:=semi_singular_binary_common_image T eta G hB w (R.low.hInj w hw) hRow hdet
  have hFull:=semi_common_image_full_rows T eta heta G hB w (R.low.hInj w hw) b' hb' hImage
  have hLift(j:J):b'∈(K∙(T.W j.val).mulVec a)⊔(K∙k):=
    common_image_station_lift T eta a k b' (d j) heta (hD j) G hB w j.val hFull (fun u=>hStation u j)
  have hbk:b'∉K∙k:=by
    intro hh
    obtain ⟨c',hc'⟩:=Submodule.mem_span_singleton.mp hh
    have hc0:c'=0:=by have hh:=congrFun hc' 2;simpa [k,unitVec,Pi.smul_apply,hb2] using hh
    apply hb';rw [←hc',hc0,zero_smul]
  have hkb:k∉K∙b':=by
    intro hh
    obtain ⟨c',hc'⟩:=Submodule.mem_span_singleton.mp hh
    have hh:=congrFun hc' 2
    simpa [k,unitVec,Pi.smul_apply,hb2] using hh
  let q:Fin 2→K:=![-b' 1,b' 0]
  let q3:=binaryInputLift semiAxes q
  have hq0:q3≠0:=by
    intro hh
    have h0:=congrFun hh 0
    have h1:=congrFun hh 1
    have hb0':b' 0=0:=by simpa [q3,q,semi_binary_lift_data] using h1
    have hb1':b' 1=0:=by simpa [q3,q,semi_binary_lift_data] using h0
    exact hb' (by funext j;fin_cases j <;>simp [hb0',hb1',hb2])
  have hqk:dotProduct q3 k=0:=by simpa [k,unitVec] using (semi_binary_lift_data q).2.2
  have hqb:dotProduct q3 b'=0:=by
    change dotProduct (binaryInputLift semiAxes q) b'=0
    rw [dotProduct,Fin.sum_univ_three,(semi_binary_lift_data q).1,(semi_binary_lift_data q).2.1,(semi_binary_lift_data q).2.2]
    simp [q];ring
  have hAnn(u:Fin 3→K):Matrix.vecMul q3 (PartialRep T eta G hB u w).val=0:=by
    let x:=u-u 2•k
    have hx:x 2=0:=by simp [x,k,unitVec]
    have hu:u=x+u 2•k:=by dsimp [x];abel
    conv_lhs=>rw [hu]
    change Matrix.vecMul q3 (PartialRepInU T eta G hB w (x+u 2•k)).val=0
    rw [map_add,map_smul]
    change Matrix.vecMul q3 ((PartialRep T eta G hB x w).val+u 2•(PartialRep T eta G hB k w).val)=0
    obtain ⟨s',hs'⟩:=pointBank_outer_exists b' _ (hImage x hx)
    rw [hs',hPoint,Matrix.vecMul_add,Matrix.vecMul_smul,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec,hqb,hqk,zero_smul,zero_smul,smul_zero,zero_add]
  have hK0:∀ r∈R1,projectedOuterPair k r∈L:=by
    have hle:R1≤L.comap (projectedOuterPair k):=by
      unfold R1 partialSecondResponseSpace
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨⟨u,theta⟩,rfl⟩,rfl⟩
      exact projected_response_outer_mem h eta G hB semiAxes wf wg k theta u (fun i hi=>by rw [alpha_outer_eval,R.hU i hi,zero_dotProduct])
    exact hle
  have hT0:∀ r∈R2,projectedOuterPair p r∈L:=by
    rintro r ⟨u,rfl⟩
    change projectedOuterPair p (pairDropRows semiAxes (partialProbePairAt T eta G hB wf wg R.theta u))∈L
    rw [partialProbePairAt_projected_apply]
    exact projected_response_outer_mem h eta G hB semiAxes wf wg p R.theta u R.hA
  have hSc(u theta:Fin 3→K):projectedPairScalar q t (projectedResponsePair semiAxes wf wg (partialSecondResponse T eta G hB u theta))=0:=by
    rw [semi_projected_response_scalar,←hwForm,Matrix.dotProduct_mulVec,hAnn u,zero_dotProduct]
  have hKer1:R1≤(projectedPairScalar q t).ker:=by
    unfold R1 partialSecondResponseSpace
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨⟨u,theta⟩,rfl⟩,rfl⟩
    exact LinearMap.mem_ker.mpr (hSc u theta)
  have hKer2:R2≤(projectedPairScalar q t).ker:=by
    rintro _ ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    change projectedPairScalar q t (pairDropRows semiAxes (partialProbePairAt T eta G hB wf wg R.theta u))=0
    rw [partialProbePairAt_projected_apply]
    exact hSc u R.theta
  have hResponder:∃ i:G,partialWordVector T eta G wf wg i≠0∧(T.W i.val).mulVec a∉K∙k:=by
    by_contra! hn
    exact c.q5_I5_projected_common_left_impossible heta hI.le G R.hG hB a s k k k R.ha R.hs hk hk
      R.h3 R.hsub R.hcap wf wg R.low.hf R.low.hg R.low.hV R.hgen R.low.hframe R.hq R.low.hIgen R.low.hpair R.low.hVnz hn
  obtain ⟨i0,hi0,hiW⟩:=hResponder
  let X:=responseDropPair semiAxes wf wg (partialSecondSpanMap T eta G (Pi.single i0 1))
  have hX:X∈L:=⟨_,⟨_,rfl⟩,rfl⟩
  have hiRay:partialWordVector T eta G wf wg i0∈K∙b0:=(hRuling i0).resolve_left hiW
  have hiw:w.val i0=0:=rulingWord_eval_zero T eta G wf wg b0 i0 hiRay
  have hX0:projectedContract q t X=0:=by
    rw [semi_projected_contract_generator]
    have hh:t 0*wf.val i0+t 1*wg.val i0=0:=by
      have hh:=congrArg (fun z':partialSecondConductor T eta G=>z'.val i0) hwForm
      change w.val i0=t 0*wf.val i0+t 1*wg.val i0 at hh
      exact hh.symm.trans hiw
    rw [hh,zero_smul]
  have hXa:projectedPairEval a X≠0:=by
    intro hz'
    have hForm:projectedPairEval a X=Matrix.vecMulVec (fun j=>(T.W i0.val).mulVec a (semiAxes j)) (partialWordVector T eta G wf wg i0):=by
      have hS (w':partialSecondConductor T eta G):partialSecondSpanMap T eta G (Pi.single i0 1) w'=w'.val i0•T.W i0.val:=by
        change (∑ j:G,((Pi.single i0 1:G→K) j*w'.val j)•T.W j.val)=_
        simp [Pi.single_apply,ite_mul]
      ext p' q'
      change (∑ j:Fin 3,a j*(partialSecondSpanMap T eta G (Pi.single i0 1) (twoWordFrame wf wg q') (semiAxes p') j))=_
      rw [hS]
      fin_cases q' <;>simp [twoWordFrame,partialWordVector,Matrix.mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
    rw [hForm] at hz'
    have hLeft:(fun j=>(T.W i0.val).mulVec a (semiAxes j))≠0:=by
      intro he';apply hiW
      refine Submodule.mem_span_singleton.mpr ⟨(T.W i0.val).mulVec a 2,?_⟩
      funext j
      fin_cases j
      · have hh:=congrFun he' 0;simpa [k,unitVec,semiAxes] using hh.symm
      · have hh:=congrFun he' 1;simpa [k,unitVec,semiAxes] using hh.symm
      · simp [k,unitVec]
    obtain ⟨p',hp'⟩:=M3Pointcap.exists_nonzero_coord hLeft
    obtain ⟨q',hq'⟩:=M3Pointcap.exists_nonzero_coord hi0
    exact mul_ne_zero hp' hq' (congrFun (congrFun hz' p') q')
  have hDim:=projected_contract_rank_budget L R1 R2 a k p hk R.hp R.hka R.hpa q t hK0 hT0 hKer1 hKer2 X hX hX0 hXa
  have hRank1:Module.finrank K (L.map (projectedContract q t))≤1:=by
    change Module.finrank K L≤Module.finrank K R1+Module.finrank K R2+2 at hBudget
    omega
  obtain ⟨p',hp',hP⟩:∃ p':Fin 3→K,p'≠0∧L.map (projectedContract q t)≤K∙p':=by
    by_cases hz':L.map (projectedContract q t)=⊥
    · exact ⟨unitVec 0,unitVec_nonzero 0,by rw [hz'];exact bot_le⟩
    · obtain ⟨v,hv,hv0⟩:=(Submodule.ne_bot_iff _).mp hz'
      have hEq:K∙v=L.map (projectedContract q t):=Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hv) (by rw [finrank_span_singleton hv0];exact hRank1)
      exact ⟨v,hv0,hEq.ge⟩
  have hRet(i:G)(hi:w.val i≠0):Matrix.vecMul q3 (T.W i.val)∈K∙p':=by
    apply projected_contract_retained_rows T eta G wf wg q t p' hP i
    have hh:=congrArg (fun z':partialSecondConductor T eta G=>z'.val i) hwForm
    change w.val i=t 0*wf.val i+t 1*wg.val i at hh
    rwa [←hh]
  let Z:=G.filter (fun i=>∀ hi:i∈G,w.val ⟨i,hi⟩=0)
  obtain ⟨v,hv⟩:=inactive_word_literal_v_ray T eta a k r heta hr0 hrEta G hB w hPoint R.hgen
  obtain ⟨j,hj⟩:J.Nonempty:=Finset.card_pos.mp (by have hh:=R.h3;change J.card=3 at hh;omega)
  let j':J:=⟨j,hj⟩
  have hInactive:Z.card≤6:=by
    apply inactive_two_probe_capacity_six h hI.le b' k v hb' hkb Z
    · intro i hi
      let iG:G:=⟨i,(Finset.mem_filter.mp hi).1⟩
      have hh:=inactive_word_ann_common_image T eta b' G hB w hFull iG ((Finset.mem_filter.mp hi).2 iG.property)
      exact hPair.literal_lift_annihilation i j b' (hLift j') hh
    · intro i hi
      exact hv ⟨i,(Finset.mem_filter.mp hi).1⟩ ((Finset.mem_filter.mp hi).2 _)
  have hsk:dotProduct s k=0:=by
    have hh:=R.low.hV j (Finset.mem_compl.mp (R.hsub hj))
    rw [(hbd j').2,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at hh
    have hd0:d j'≠0:=by
      intro he';apply hD j';rw [he'];exact Submodule.zero_mem _
    exact (smul_eq_zero.mp hh).resolve_right hd0
  have hStationAct(j:J):∃ u:Fin 3→K,T.beta (PartialRep T eta G hB u w).val j.val≠0:=
    common_image_station_all_beta_active h eta a s k b' heta R.ha R.hs hb' hbk G hB w R.h3 d (fun i=>(hbd i).2) hD hsk hFull hLift j
  have hExtra:∃ e∉G,e∉J∧∃ u:Fin 3→K,T.beta (PartialRep T eta G hB u w).val e≠0:=by
    by_contra! hn'
    have hSkew:=zero_skew_of_station_only_beta h eta G J R.hsub (by rw [R.hW0,R.h3]) hB w hn'
    exact c.semi_singular_word_not_original G hB w hw hdet
      (partial_word_prop_original_of_zero_skew T eta u0 G hB w z hz ht hn hSkew)
  have hU5:=fixed_I5_omitted_U_rank_five h G R.hG a s R.ha R.hs R.h3 R.hsub
    R.extras.e R.extras.f R.extras.heG R.extras.hfG R.hind
  exact thin_fourteen_of_active_word h hI.le eta q3 p' hq0 hp' G J R.hg R.hG R.h3 R.hsub hU5 hB w hInactive hRet hAnn
    (fun i hi=>hStationAct ⟨i,hi⟩) hExtra

#print axioms RegularResponseRows.semi_I5_rank_one_eval_impossible
end M3Atoms
