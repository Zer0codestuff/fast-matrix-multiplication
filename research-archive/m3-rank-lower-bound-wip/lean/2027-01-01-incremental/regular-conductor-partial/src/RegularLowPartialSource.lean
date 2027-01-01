import RegularSelectedBlockRank
import RegularSelectedProductLower
import RegularI5Profile
import RegularI4GeneralQ6
import RegularI5InactiveCapacity
/-! Full shared normalized low punctured source, for either gauge and
any omitted cardinality. The exact two-word frame arises from the
actual selected multiplier and t_G=2, with no full partial-compat
premise. q in {5,6}, l=q, and exact zero-free response all follow. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

structure RegularLowPartialSource
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y) (j:Fin 3) where
  hB:Function.Injective (partialBetaLin T (regularOutside T eta (unitVec j)))
  wf:partialSecondConductor T eta (regularOutside T eta (unitVec j))
  wg:partialSecondConductor T eta (regularOutside T eta (unitVec j))
  hf:(PartialRep T eta (regularOutside T eta (unitVec j)) hB (unitVec j) wf).val=Matrix.vecMulVec (unitVec j) c.f
  hg:(PartialRep T eta (regularOutside T eta (unitVec j)) hB (unitVec j) wg).val=Matrix.vecMulVec (unitVec j) c.g
  hframe:∀ w:partialSecondConductor T eta (regularOutside T eta (unitVec j)),∃ x y:K,w=x•wf+y•wg
  hmask:∀ i∈regularOutside T eta (unitVec j),T.maskLin eta (unitVec j) i≠0
  hmask0:∀ i∉regularOutside T eta (unitVec j),T.maskLin eta (unitVec j) i=0
  hV:∀ i∉regularOutside T eta (unitVec j),(T.V i).mulVec (unitVec j)=0
  hzero:∀ w:partialSecondConductor T eta (regularOutside T eta (unitVec j)),∀ i∉regularOutside T eta (unitVec j),
    T.beta (PartialRep T eta (regularOutside T eta (unitVec j)) hB (unitVec j) w).val i=0
  hfree:∀ m∈partialMaskBank T eta (regularOutside T eta (unitVec j)),
    ∀ w∈partialSecondConductor T eta (regularOutside T eta (unitVec j)),m≠0→w≠0→m*w≠0
  hq:5≤Module.finrank K (productSpan (partialMaskBank T eta (regularOutside T eta (unitVec j)))
       (partialSecondConductor T eta (regularOutside T eta (unitVec j))))∧
      Module.finrank K (productSpan (partialMaskBank T eta (regularOutside T eta (unitVec j)))
       (partialSecondConductor T eta (regularOutside T eta (unitVec j))))≤6
  hl:Module.finrank K (partialSecondResponseSpace T eta (regularOutside T eta (unitVec j)) hB)=
      Module.finrank K (productSpan (partialMaskBank T eta (regularOutside T eta (unitVec j)))
       (partialSecondConductor T eta (regularOutside T eta (unitVec j))))
  hIgen:InactiveColumnGeneric T.V eta
  hVnz:∀ i,T.V i≠0
  hpair:BetaLiteralPairOnEta T eta
  hM:Function.Injective ((supportRestrict (regularOutside T eta (unitVec j))).comp (T.maskLin eta))
  hInj:∀ w:partialSecondConductor T eta (regularOutside T eta (unitVec j)),w≠0→
    Function.Injective (PartialRepInU T eta (regularOutside T eta (unitVec j)) hB w)

theorem LowAtomNormalizedSource.semi_low_partial_source
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta u0:Fin 3→K}
    (src:LowAtomNormalizedSource T eta u0) (he:Module.finrank K (T.conductorE eta)=4)
    (c:RegularGaugeChart T eta) (r:RegularResponseRows c.hExact eta c.z regularSemiPlane rankOneDiagonalUnit)
    (ht2:Module.finrank K (partialSecondConductor (T.gaugePS c.L c.Li c.R c.Ri) eta
      (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2)))=2):
    ∃ src':RegularLowPartialSource r 2,src'.wg=restrictedSecondWord (T.gaugePS c.L c.Li c.R c.Ri) eta
      (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2)) c.z:=by
  classical
  let T':=T.gaugePS c.L c.Li c.R c.Ri
  let k:=unitVec (K:=K) 2
  let G:=regularOutside T' eta k
  let u:=c.Li.transpose.mulVec u0
  have hn:=c.normalized_mask_on_gauge src.hn
  have hnz:=gaugePS_zero_free T eta src.hnz c.L c.Li c.R c.Ri c.hL c.hRi
  have he':Module.finrank K (T'.conductorE eta)=4:=by rw [c.conductor_eq.2.1];exact he
  have hB:=beta_restrict_injective_outside T' eta k (unitVec_nonzero 2) hnz
  have hm:∀ i∈G,T'.maskLin eta k i≠0:=fun i hi=>(Finset.mem_filter.mp hi).2
  have hm0:∀ i∉G,T'.maskLin eta k i=0:=by
    intro i hi
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have hIgen:=gaugePS_inactiveColumnGeneric T eta src.hInactive c.L c.Li c.R c.Ri c.hR
  have hVouter(i:I)(hi:i∉G):∃ b a':Fin 3→K,a' 2=0∧T'.V i=Matrix.vecMulVec b a':=by
    have hz:=regular_zeroMask_member T' eta 2 i hi
    obtain ⟨b,hb⟩:=r.semi_zero_mask_literal src.heta src.hI he' hIgen hnz i (normalized_eval_nonzero T' eta u hn i) hz
    exact ⟨b,(T'.U i).mulVec eta,hz,hb⟩
  have hV(i:I)(hi:i∉G):(T'.V i).mulVec k=0:=by
    obtain ⟨b,a',h0,hb⟩:=hVouter i hi
    rw [hb,Matrix.vecMulVec_mulVec]
    simp [k,unitVec,dotProduct_single_one,h0]
  let wf:partialSecondConductor T' eta G:=⟨regularRatioWord T' eta k k r.f,r.semi_partial_multiplier src.heta src.hI he' hnz⟩
  let wg:=restrictedSecondWord T' eta G c.z
  have hf:(PartialRep T' eta G hB k wf).val=Matrix.vecMulVec k r.f:=by
    apply partialRep_eq_of_beta_on_G
    intro i
    exact (regularRatioWord_weight T' eta k k r.f i).symm
  have hg:=r.semi_original_special_point G hB
  have hs:=r.selected_frame_of_dim_two G hB 2 ht2 wf wg hf hg
  have hzero:=selected_frame_beta_omitted_zero T' eta G hB k r.f r.g wf wg hf hg hs hV
  have hfree:=regular_partial_zeroFree_of_beta_vanish T' eta k G hB hnz hm hzero
  have hq:5≤Module.finrank K (productSpan (partialMaskBank T' eta G) (partialSecondConductor T' eta G))∧Module.finrank K (productSpan (partialMaskBank T' eta G) (partialSecondConductor T' eta G))≤6:=⟨r.semi_selected_product_at_least_five src.heta src.hI he' hnz hB hzero hfree,
    regular_partial_product_le_six c.hExact eta k src.heta (unitVec_nonzero 2) hnz⟩
  have hs':∀ w:partialSecondConductor T' eta G,∃ x y:K,w=x•wg+y•wf:=by
    intro w
    obtain ⟨x,y,hEq⟩:=hs w
    exact ⟨y,x,hEq.trans (add_comm _ _)⟩
  have hl:=r.semi_selected_l_eq_q src.heta he' G hB wf hf hm0 (hzero wf) hs'
  have hpair:=betaLiteralPair_on_gauge T eta src.hpair c.L c.Li c.R c.Ri c.hR
  have hInj(w:partialSecondConductor T' eta G)(hw:w≠0):Function.Injective (PartialRepInU T' eta G hB w):=
    partialRep_word_input_injective T' eta k G hB w hw hnz hm (hzero w)
  exact ⟨⟨hB,wf,wg,hf,hg,hs,hm,hm0,hV,hzero,hfree,hq,hl,hIgen,c.nonzero_V_on_gauge src.hV,hpair,
    retained_mask_injective_of_original c.hExact eta c.z G hB r.semi_original_injective,hInj⟩,rfl⟩

theorem LowAtomNormalizedSource.jordan_low_partial_source
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta u0:Fin 3→K}
    (src:LowAtomNormalizedSource T eta u0) (he:Module.finrank K (T.conductorE eta)=4)
    (c:RegularGaugeChart T eta) (r:RegularResponseRows c.hExact eta c.z 1 rankOneJordanUnit)
    (ht2:Module.finrank K (partialSecondConductor (T.gaugePS c.L c.Li c.R c.Ri) eta
      (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 0)))=2):
    ∃ src':RegularLowPartialSource r 0,src'.wf=restrictedSecondWord (T.gaugePS c.L c.Li c.R c.Ri) eta
      (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 0)) c.z:=by
  classical
  let T':=T.gaugePS c.L c.Li c.R c.Ri
  let k:=unitVec (K:=K) 0
  let G:=regularOutside T' eta k
  let u:=c.Li.transpose.mulVec u0
  have hn:=c.normalized_mask_on_gauge src.hn
  have hnz:=gaugePS_zero_free T eta src.hnz c.L c.Li c.R c.Ri c.hL c.hRi
  have he':Module.finrank K (T'.conductorE eta)=4:=by rw [c.conductor_eq.2.1];exact he
  have hB:=beta_restrict_injective_outside T' eta k (unitVec_nonzero 0) hnz
  have hm:∀ i∈G,T'.maskLin eta k i≠0:=fun i hi=>(Finset.mem_filter.mp hi).2
  have hm0:∀ i∉G,T'.maskLin eta k i=0:=by
    intro i hi
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have hIgen:=gaugePS_inactiveColumnGeneric T eta src.hInactive c.L c.Li c.R c.Ri c.hR
  have hVouter(i:I)(hi:i∉G):∃ b a':Fin 3→K,a' 0=0∧T'.V i=Matrix.vecMulVec b a':=by
    have hz:=regular_zeroMask_member T' eta 0 i hi
    obtain ⟨b,hb⟩:=r.jordan_zero_mask_literal src.heta src.hI he' hIgen hnz i (normalized_eval_nonzero T' eta u hn i) hz
    exact ⟨b,(T'.U i).mulVec eta,hz,hb⟩
  have hV(i:I)(hi:i∉G):(T'.V i).mulVec k=0:=by
    obtain ⟨b,a',h0,hb⟩:=hVouter i hi
    rw [hb,Matrix.vecMulVec_mulVec]
    simp [k,unitVec,dotProduct_single_one,h0]
  let wf:=restrictedSecondWord T' eta G c.z
  let wg:partialSecondConductor T' eta G:=⟨regularRatioWord T' eta k k r.g,r.jordan_partial_multiplier src.heta src.hI he' hnz⟩
  have hg:(PartialRep T' eta G hB k wg).val=Matrix.vecMulVec k r.g:=by
    apply partialRep_eq_of_beta_on_G
    intro i
    exact (regularRatioWord_weight T' eta k k r.g i).symm
  have hf:=r.jordan_original_special_point G hB
  have hs:=r.selected_frame_of_dim_two G hB 0 ht2 wf wg hf hg
  have hzero:=selected_frame_beta_omitted_zero T' eta G hB k r.f r.g wf wg hf hg hs hV
  have hfree:=regular_partial_zeroFree_of_beta_vanish T' eta k G hB hnz hm hzero
  have hq:5≤Module.finrank K (productSpan (partialMaskBank T' eta G) (partialSecondConductor T' eta G))∧Module.finrank K (productSpan (partialMaskBank T' eta G) (partialSecondConductor T' eta G))≤6:=⟨r.jordan_selected_product_at_least_five src.heta src.hI he' hnz hB hzero,
    regular_partial_product_le_six c.hExact eta k src.heta (unitVec_nonzero 0) hnz⟩
  have hl:=r.jordan_selected_l_eq_q src.heta he' G hB wg hg hm0 (hzero wg) hs
  have hpair:=betaLiteralPair_on_gauge T eta src.hpair c.L c.Li c.R c.Ri c.hR
  have hInj(w:partialSecondConductor T' eta G)(hw:w≠0):Function.Injective (PartialRepInU T' eta G hB w):=
    partialRep_word_input_injective T' eta k G hB w hw hnz hm (hzero w)
  exact ⟨⟨hB,wf,wg,hf,hg,hs,hm,hm0,hV,hzero,hfree,hq,hl,hIgen,c.nonzero_V_on_gauge src.hV,hpair,
    retained_mask_injective_of_original c.hExact eta c.z G hB r.jordan_original_injective,hInj⟩,rfl⟩

#print axioms LowAtomNormalizedSource.semi_low_partial_source
#print axioms LowAtomNormalizedSource.jordan_low_partial_source
end M3Atoms
