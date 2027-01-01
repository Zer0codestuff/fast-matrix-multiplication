import RegularI4FixedChartQ5
import RegularI4GeneralQ6
import RegularI4GeneralMoment
import RegularQ5L4Forced
import RegularSemiGeneralQ5L4Terminal
/-! Full general-I4 semisimple q5 chart endpoint. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]
theorem LowAtomNormalizedSource.semi_I4_general_q5_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta u0 : Fin 3 → K}
    (src : LowAtomNormalizedSource T eta u0) (hgen:FixedAxesGeneric T eta) (hCross:FixedCrossAxesGeneric T eta)
    (hd : Module.finrank K (T.conductorD eta)=2)
    (he : Module.finrank K (T.conductorE eta)=4)
    (ht : Module.finrank K (T.secondZ eta)=1)
    (c : RegularGaugeChart T eta)
    (r : RegularResponseRows c.hExact eta c.z regularSemiPlane rankOneDiagonalUnit)
    (h4 : ((regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2))ᶜ).card=4)
    (hLaw:∀ a s:Fin 3 → K,a≠0 → s≠0 → (activeSlice (T.gaugePS c.L c.Li c.R c.Ri) (Matrix.vecMulVec a s)).card=3 → 
      MovingI4LawOnChart (T.gaugePS c.L c.Li c.R c.Ri) eta a s)
    (hq:Module.finrank K (productSpan (partialMaskBank (T.gaugePS c.L c.Li c.R c.Ri) eta
        (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2)))
      (partialSecondConductor (T.gaugePS c.L c.Li c.R c.Ri) eta (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2))))=5) : False := by
  classical
  let T' := T.gaugePS c.L c.Li c.R c.Ri
  let k := unitVec (K:=K) 2
  let G := regularOutside T' eta k
  have h4':(Gᶜ).card=4:=h4
  obtain ⟨J0,hsub,⟨hc,a,s,ha,hs,hset⟩,hW0,hW,hdim⟩ := src.semi_I4_exact_profile hd he ht c r h4
  have h3 : (activeSlice T' (Matrix.vecMulVec a s)).card=3 := hset ▸ hc
  have hJ' : activeSlice T' (Matrix.vecMulVec a s)⊆Gᶜ := hset ▸ hsub
  let u := c.Li.transpose.mulVec u0
  have hn := c.normalized_mask_on_gauge src.hn
  have hnz := gaugePS_zero_free T eta src.hnz c.L c.Li c.R c.Ri c.hL c.hRi
  have he' : Module.finrank K (T'.conductorE eta)=4 := by rw [c.conductor_eq.2.1];exact he
  have ha2 := station_axis_zero_of_subset c.hExact eta u a s hn ha hs h3 2 hJ'
  have hcap := c.evalPointCapacity_on_gauge src.hEvalPoint
  have heq : Module.finrank K (labelSpan (K:=K) T'.W Gᶜ)=Module.finrank K (labelSpan (K:=K) T'.W (activeSlice T' (Matrix.vecMulVec a s))) := by rw [hset,hW,hW0]
  have hB := beta_restrict_injective_outside T' eta k (unitVec_nonzero 2) hnz
  have hU := rankOne_support3_bank c.hExact a s ha hs (by simp) h3
  have hD := first_support_of_equal_omitted_W_rank c.hExact eta G hcap a s ha hs h3 hJ' heq
  have hcompat := partialCompatModulo_of_first_support c.hExact eta G (activeSlice T' (Matrix.vecMulVec a s)) hB a (fun i hi=>hU ▸ activeU_mem T' _ i hi) hD
  have hp := r.semi_partial_point_of_equal_W_rank src.heta he' u hn hcap a s ha hs h3 hJ' heq hB
  have hIgen := gaugePS_inactiveColumnGeneric T eta src.hInactive c.L c.Li c.R c.Ri c.hR
  have hVouter (i:I) (hi:i∉G):∃ b a':Fin 3 → K,a' 2=0∧T'.V i=Matrix.vecMulVec b a' := by
    have hz:=regular_zeroMask_member T' eta 2 i hi
    obtain ⟨b,hb⟩:=r.semi_zero_mask_literal src.heta src.hI he' hIgen hnz i (normalized_eval_nonzero T' eta u hn i) hz
    exact ⟨b,(T'.U i).mulVec eta,hz,hb⟩
  have hV (i:I) (hi:i∉G): (T'.V i).mulVec k=0:=by
    obtain ⟨b,a',h0,hb⟩:=hVouter i hi
    rw [hb,Matrix.vecMulVec_mulVec]
    simp [k,unitVec,dotProduct_single_one,h0]
  have hzero (w:partialSecondConductor T' eta G) (i:I) (hi:i∉G) : T'.beta (PartialRep T' eta G hB k w).val i=0:=by
    obtain ⟨b,a',h0,hb⟩:=hVouter i hi
    exact beta_zero_of_point_and_outer T' 2 i _ (hp w) a' b h0 hb
  have hgen' := fixedAxesGeneric_on_gauge src.hm.1 eta hgen
    (pointCapacity_actual_fin3 src.hm.1.reverse.rotate src.hI.le) src.hV c.L c.Li c.R c.Ri c.hL c.hLi c.hR c.hRi
    J0 Gᶜ a s k ha hs (unitVec_nonzero 2) hc (by rw [h4']) hset (fun i hi=>hV i (Finset.mem_compl.mp hi))
  have hm:∀ i∈G,T'.maskLin eta k i≠0:=fun i hi=>(Finset.mem_filter.mp hi).2
  let wf:partialSecondConductor T' eta G:=⟨regularRatioWord T' eta k k r.f,r.semi_partial_multiplier src.heta src.hI he' hnz⟩
  let wg:=restrictedSecondWord T' eta G c.z
  have hf:(PartialRep T' eta G hB k wf).val=Matrix.vecMulVec k r.f:=by
    apply partialRep_eq_of_beta_on_G
    intro i
    exact (regularRatioWord_weight T' eta k k r.f i).symm
  have hg:=r.semi_original_special_point G hB
  have hframe:=r.partial_two_word_frame src.heta G hB 2 hm hp wf wg hf hg
  have hl:=r.semi_partial_l_eq_q src.heta he' G hB a ha2 hcompat hm hp wf hf
  rw [hq] at hl
  have hCross' := fixedCrossAxesGeneric_on_gauge src.hm.1 eta hCross
    (pointCapacity_actual_fin3 src.hm.1.reverse.rotate src.hI.le) src.hV c.L c.Li c.R c.Ri c.hL c.hLi c.hR c.hRi
    J0 Gᶜ a s k ha hs (unitVec_nonzero 2) hc (by rw [h4']) hset (fun i hi=>hV i (Finset.mem_compl.mp hi))
  have hM:=retained_mask_injective_of_original c.hExact eta c.z G hB r.semi_original_injective
  have hP:=I4_individual_projection_budget c.hExact eta a s k ha hs G h4 hB h3 hJ' hcap wf wg
  have hDim:=partialSecondSpan_budget c.hExact eta k G hB hm hM hzero
  have hg17:G.card=17:=by have hh:=Finset.card_compl G;rw [h4,src.hI] at hh;omega
  rw [hl] at hP
  rw [hg17] at hDim
  change Module.finrank K (dyadTwoBank (fun i:G=>(T'.W i.val).mulVec a) (partialWordVector T' eta G wf wg))+2*5≤Module.finrank K (partialSecondSpanMap T' eta G).range at hP
  change Module.finrank K (partialSecondSpanMap T' eta G).range+3≤17 at hDim
  have hLle:Module.finrank K (dyadTwoBank (fun i:G=>(T'.W i.val).mulVec a) (partialWordVector T' eta G wf wg))≤4:=by omega
  have hL4:=r.semi_q5_I4_projected_rank_four src.heta he' G h4 hB a s ha hs ha2 hcompat h3 hJ' hcap wf wg hf hg hzero hV hgen' hm hCross' hIgen hnz hLle
  obtain ⟨hspan,hker⟩:=general_I4_q5_exact_span_and_moments c.hExact eta a s k ha hs src.hI G h4 hB h3 hJ' hcap wf wg hzero hm hM hl hL4
  have hm0:∀ i∉G,T'.maskLin eta k i=0:=by intro i hi';by_contra hn';exact hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn'⟩)
  exact r.semi_general_q5_L4_terminal src.heta he' src.hI G h4 hB a s ha hs ha2 hcompat h3 hJ' hcap (c.evalPlaneCapacity_on_gauge src.hEvalPlane)
    wf hf hzero hV hm hm0 hnz (gaugePS_matrixDirectionGeneric T eta src.hdir c.L c.Li c.R c.Ri c.hLi)
    (fun i=>normalized_eval_nonzero T' eta u hn i) hframe hq hspan hker hM (hLaw a s ha hs h3)


#print axioms LowAtomNormalizedSource.semi_I4_general_q5_impossible
end M3Atoms
