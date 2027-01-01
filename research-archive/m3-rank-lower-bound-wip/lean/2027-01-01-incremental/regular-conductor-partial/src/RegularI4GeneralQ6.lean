import RegularI4GeneralProjection
import RegularI4FixedChartQ6
/-! Native full-product q6 exclusion at any four-label omitted chart.
Unlike the earlier fixed-plane implementation, the two extra quotient
rows can differ. This is the entire moving-plane q6 branch. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.general_I4_q6_native
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {A B:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z A B)
    (heta:eta≠0) (hI:Fintype.card I=21) (G:Finset I) (hG:Gᶜ.card=4) (hB:Function.Injective (partialBetaLin T G))
    (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3) (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hcap:EvalPointCapacity T eta) (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB k wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB k wg).val=Matrix.vecMulVec k c.g)
    (hzero:∀ (w:partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB k w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hgen:FixedResponderMomentGeneric T eta a k)
    (hm:∀ i∈G,T.maskLin eta k i≠0) (hinj:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hIgen:InactiveColumnGeneric T.V eta) (hVnz:∀ i,T.V i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=6)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=6):False:=by
  have hb (i:G):partialWordVector T eta G wf wg i≠0:=by
    intro hz
    have hh:=c.full_partial_no_inactive heta G hB hq hIgen hVnz i wf wg hframe
    have h0:=congrFun hz 0
    have h1:=congrFun hz 1
    exact hh.elim (fun h=>h h0) (fun h=>h h1)
  have hP:=I4_individual_projection_budget h eta a s k ha hs G hG hB h3 hsub hcap wf wg
  have hD:=partialSecondSpan_budget h eta k G hB hm hinj hzero
  have hg17:G.card=17:=by have hh:=Finset.card_compl G;rw [hG,hI] at hh;omega
  rw [hl] at hP
  rw [hg17] at hD
  exact c.projected_rank_two_groups_impossible heta G (by omega) hB a k k ha hk wf wg hf hg hzero hV hgen hm hb (by omega)

theorem LowAtomNormalizedSource.semi_I4_general_q6_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta u0 : Fin 3→K}
    (src : LowAtomNormalizedSource T eta u0) (hgen:FixedAxesGeneric T eta)
    (hd : Module.finrank K (T.conductorD eta)=2)
    (he : Module.finrank K (T.conductorE eta)=4)
    (ht : Module.finrank K (T.secondZ eta)=1)
    (c : RegularGaugeChart T eta)
    (r : RegularResponseRows c.hExact eta c.z regularSemiPlane rankOneDiagonalUnit)
    (h4 : ((regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2))ᶜ).card=4)
    (hq:Module.finrank K (productSpan (partialMaskBank (T.gaugePS c.L c.Li c.R c.Ri) eta
        (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2)))
      (partialSecondConductor (T.gaugePS c.L c.Li c.R c.Ri) eta (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2))))=6) : False := by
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
  have hVouter (i:I) (hi:i∉G):∃ b a':Fin 3→K,a' 2=0∧T'.V i=Matrix.vecMulVec b a' := by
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
  exact r.general_I4_q6_native src.heta src.hI G h4 hB a s k ha hs (unitVec_nonzero 2) h3 hJ' hcap wf wg hf hg
    hzero hV hgen' hm (retained_mask_injective_of_original c.hExact eta c.z G hB r.semi_original_injective) hIgen (c.nonzero_V_on_gauge src.hV) hframe hq hl

theorem LowAtomNormalizedSource.jordan_I4_general_q6_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta u0 : Fin 3→K}
    (src : LowAtomNormalizedSource T eta u0) (hgen:FixedAxesGeneric T eta)
    (hd : Module.finrank K (T.conductorD eta)=2)
    (he : Module.finrank K (T.conductorE eta)=4)
    (ht : Module.finrank K (T.secondZ eta)=1)
    (c : RegularGaugeChart T eta)
    (r : RegularResponseRows c.hExact eta c.z 1 rankOneJordanUnit)
    (h4 : ((regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 0))ᶜ).card=4)
    (hq:Module.finrank K (productSpan (partialMaskBank (T.gaugePS c.L c.Li c.R c.Ri) eta
        (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 0)))
      (partialSecondConductor (T.gaugePS c.L c.Li c.R c.Ri) eta (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 0))))=6) : False := by
  classical
  let T' := T.gaugePS c.L c.Li c.R c.Ri
  let k := unitVec (K:=K) 0
  let G := regularOutside T' eta k
  have h4':(Gᶜ).card=4:=h4
  obtain ⟨J0,hsub,⟨hc,a,s,ha,hs,hset⟩,hW0,hW,hdim⟩ := src.jordan_I4_exact_profile hd he ht c r h4
  have h3 : (activeSlice T' (Matrix.vecMulVec a s)).card=3 := hset ▸ hc
  have hJ' : activeSlice T' (Matrix.vecMulVec a s)⊆Gᶜ := hset ▸ hsub
  let u := c.Li.transpose.mulVec u0
  have hn := c.normalized_mask_on_gauge src.hn
  have hnz := gaugePS_zero_free T eta src.hnz c.L c.Li c.R c.Ri c.hL c.hRi
  have hd' : Module.finrank K (T'.conductorD eta)=2 := by rw [c.conductor_eq.1];exact hd
  have he' : Module.finrank K (T'.conductorE eta)=4 := by rw [c.conductor_eq.2.1];exact he
  have ha0 := station_axis_zero_of_subset c.hExact eta u a s hn ha hs h3 0 hJ'
  have hmJ:∀ i∈activeSlice T' (Matrix.vecMulVec a s),T'.maskLin eta k i=0:=by
    intro i hi;by_contra hn;exact (Finset.mem_compl.mp (hJ' hi)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have ha2:=r.jordan_station_second_nonzero src.heta he' u a s hn ha hs h3 ha0 hmJ
  have hcap := c.evalPointCapacity_on_gauge src.hEvalPoint
  have heq : Module.finrank K (labelSpan (K:=K) T'.W Gᶜ)=Module.finrank K (labelSpan (K:=K) T'.W (activeSlice T' (Matrix.vecMulVec a s))) := by rw [hset,hW,hW0]
  have hB := beta_restrict_injective_outside T' eta k (unitVec_nonzero 0) hnz
  have hU := rankOne_support3_bank c.hExact a s ha hs (by simp) h3
  have hD := first_support_of_equal_omitted_W_rank c.hExact eta G hcap a s ha hs h3 hJ' heq
  have hcompat := partialCompatModulo_of_first_support c.hExact eta G (activeSlice T' (Matrix.vecMulVec a s)) hB a (fun i hi=>hU ▸ activeU_mem T' _ i hi) hD
  have hp := r.jordan_partial_point_of_equal_W_rank src.heta hd' he' u hn hcap a s ha hs h3 hJ' heq hB
  have hIgen := gaugePS_inactiveColumnGeneric T eta src.hInactive c.L c.Li c.R c.Ri c.hR
  have hVouter (i:I) (hi:i∉G):∃ b a':Fin 3→K,a' 0=0∧T'.V i=Matrix.vecMulVec b a' := by
    have hz:=regular_zeroMask_member T' eta 0 i hi
    obtain ⟨b,hb⟩:=r.jordan_zero_mask_literal src.heta src.hI he' hIgen hnz i (normalized_eval_nonzero T' eta u hn i) hz
    exact ⟨b,(T'.U i).mulVec eta,hz,hb⟩
  have hV (i:I) (hi:i∉G): (T'.V i).mulVec k=0:=by
    obtain ⟨b,a',h0,hb⟩:=hVouter i hi
    rw [hb,Matrix.vecMulVec_mulVec]
    simp [k,unitVec,dotProduct_single_one,h0]
  have hzero (w:partialSecondConductor T' eta G) (i:I) (hi:i∉G) : T'.beta (PartialRep T' eta G hB k w).val i=0:=by
    obtain ⟨b,a',h0,hb⟩:=hVouter i hi
    exact beta_zero_of_point_and_outer T' 0 i _ (hp w) a' b h0 hb
  have hgen' := fixedAxesGeneric_on_gauge src.hm.1 eta hgen
    (pointCapacity_actual_fin3 src.hm.1.reverse.rotate src.hI.le) src.hV c.L c.Li c.R c.Ri c.hL c.hLi c.hR c.hRi
    J0 Gᶜ a s k ha hs (unitVec_nonzero 0) hc (by rw [h4']) hset (fun i hi=>hV i (Finset.mem_compl.mp hi))
  have hm:∀ i∈G,T'.maskLin eta k i≠0:=fun i hi=>(Finset.mem_filter.mp hi).2
  let wf:=restrictedSecondWord T' eta G c.z
  let wg:partialSecondConductor T' eta G:=⟨regularRatioWord T' eta k k r.g,r.jordan_partial_multiplier src.heta src.hI he' hnz⟩
  have hg:(PartialRep T' eta G hB k wg).val=Matrix.vecMulVec k r.g:=by
    apply partialRep_eq_of_beta_on_G
    intro i
    exact (regularRatioWord_weight T' eta k k r.g i).symm
  have hf:=r.jordan_original_special_point G hB
  have hframe:=r.partial_two_word_frame src.heta G hB 0 hm hp wf wg hf hg
  have hl:=r.jordan_partial_l_eq_q src.heta he' G hB a ha0 ha2 hcompat hm hp wg hg
  rw [hq] at hl
  exact r.general_I4_q6_native src.heta src.hI G h4 hB a s k ha hs (unitVec_nonzero 0) h3 hJ' hcap wf wg hf hg
    hzero hV hgen' hm (retained_mask_injective_of_original c.hExact eta c.z G hB r.jordan_original_injective) hIgen (c.nonzero_V_on_gauge src.hV) hframe hq hl

#print axioms LowAtomNormalizedSource.semi_I4_general_q6_impossible
#print axioms LowAtomNormalizedSource.jordan_I4_general_q6_impossible
end M3Atoms
