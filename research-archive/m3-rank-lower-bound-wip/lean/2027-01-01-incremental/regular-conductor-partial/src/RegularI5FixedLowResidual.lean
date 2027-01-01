import RegularI4FixedChartQ5
import RegularLowPartialSource
import RegularI5FixedQuotient
import RegularI5RetainedWRank
/-! Genuine normalized fixed-I5 low punctured source. All R1 quotient
cases and all q6 cases are eliminated, leaving only q5 with two
independent literal quotient rows and their transverse fixed inner
direction. This record supplies shared exact guards to the remaining
semisimple/Jordan algebraic terminal proofs. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

structure FixedI5R2Q5Source
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y) (j:Fin 3) where
  low:RegularLowPartialSource c j
  a:Fin 3→K
  s:Fin 3→K
  ha:a≠0
  hs:s≠0
  hka:dotProduct (unitVec j) a=0
  hG:((regularOutside T eta (unitVec j))ᶜ).card=5
  hg:(regularOutside T eta (unitVec j)).card=16
  h3:(activeSlice T (Matrix.vecMulVec a s)).card=3
  hsub:activeSlice T (Matrix.vecMulVec a s)⊆(regularOutside T eta (unitVec j))ᶜ
  hW0:Module.finrank K (labelSpan (K:=K) T.W (activeSlice T (Matrix.vecMulVec a s)))=3
  hWI:Module.finrank K (labelSpan (K:=K) T.W (regularOutside T eta (unitVec j))ᶜ)=4
  hWG:Module.finrank K (labelSpan (K:=K) T.W (regularOutside T eta (unitVec j)))=8
  hU:∀ i∉regularOutside T eta (unitVec j),Matrix.vecMul (unitVec j) (T.U i)=0
  extras:FixedI5Extras T eta (regularOutside T eta (unitVec j)) (activeSlice T (Matrix.vecMulVec a s)) a
  hind:LinearIndependent K ![(pointBank a).mkQ (T.U extras.e),(pointBank a).mkQ (T.U extras.f)]
  p:Fin 3→K
  theta:Fin 3→K
  hp:p∉K∙unitVec j
  hpa:dotProduct p a=0
  htheta:theta∉K∙eta
  hRowE:Matrix.vecMul p (T.U extras.e)≠0
  hRowInd:Matrix.vecMul p (T.U extras.f)∉K∙Matrix.vecMul p (T.U extras.e)
  hA:∀ i∉regularOutside T eta (unitVec j),T.alpha (Matrix.vecMulVec theta p) i=0
  hgen:FixedResponderMomentGeneric T eta a (unitVec j)
  hCross:FixedCrossRankGeneric T eta a (unitVec j)
  hcap:EvalPointCapacity T eta
  hplane:EvalPlaneCapacity T eta
  hq:Module.finrank K (productSpan
    (partialMaskBank T eta (regularOutside T eta (unitVec j)))
    (partialSecondConductor T eta (regularOutside T eta (unitVec j))))=5
  hl:Module.finrank K (partialSecondResponseSpace T eta (regularOutside T eta (unitVec j)) low.hB)=5

theorem LowAtomNormalizedSource.semi_fixed_I5_low_reduces_R2_q5
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta u0:Fin 3→K}
    (src:LowAtomNormalizedSource T eta u0) (hgen:FixedAxesGeneric T eta) (hCross:FixedCrossAxesGeneric T eta)
    (hd:Module.finrank K (T.conductorD eta)=2) (he:Module.finrank K (T.conductorE eta)=4) (ht:Module.finrank K (T.secondZ eta)=1)
    (c:RegularGaugeChart T eta) (r:RegularResponseRows c.hExact eta c.z regularSemiPlane rankOneDiagonalUnit)
    (h5:((regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2))ᶜ).card=5)
    (ht2:Module.finrank K (partialSecondConductor (T.gaugePS c.L c.Li c.R c.Ri) eta
      (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2)))=2)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H≤2)
    (hbank:∀ i∉regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2),(T.gaugePS c.L c.Li c.R c.Ri).U i∈columnBank H):
    ∃ R:FixedI5R2Q5Source r 2,R.low.wg=restrictedSecondWord (T.gaugePS c.L c.Li c.R c.Ri) eta
      (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2)) c.z:=by
  classical
  let T':=T.gaugePS c.L c.Li c.R c.Ri
  let k:=unitVec (K:=K) 2
  let G:=regularOutside T' eta k
  let u:=c.Li.transpose.mulVec u0
  have hn:=c.normalized_mask_on_gauge src.hn
  have hnz:=gaugePS_zero_free T eta src.hnz c.L c.Li c.R c.Ri c.hL c.hRi
  have hd':Module.finrank K (T'.conductorD eta)=2:=by rw [c.conductor_eq.1];exact hd
  have he':Module.finrank K (T'.conductorE eta)=4:=by rw [c.conductor_eq.2.1];exact he
  have ht':Module.finrank K (T'.secondZ eta)=1:=by rw [c.conductor_eq.2.2];exact ht
  have hk:k≠0:=unitVec_nonzero 2
  have hcap:=c.evalPointCapacity_on_gauge src.hEvalPoint
  have hplane:=c.evalPlaneCapacity_on_gauge src.hEvalPlane
  have hg16:G.card=16:=by have hh:=Finset.card_compl G;rw [h5,src.hI] at hh;omega
  obtain ⟨J0,⟨hc,a,s,ha,hs,hset⟩,hsub⟩:=src.regular_chart_omitted_atom hd c 2 2 (r.semi_special_firstrep src.heta)
  have h3:(activeSlice T' (Matrix.vecMulVec a s)).card=3:=hset ▸ hc
  have hsub':activeSlice T' (Matrix.vecMulVec a s)⊆Gᶜ:=hset ▸ hsub
  have ha2:=station_axis_zero_of_subset c.hExact eta u a s hn ha hs h3 2 hsub'
  have hka:dotProduct k a=0:=by simpa [k,unitVec,dotProduct_single_one] using ha2
  obtain ⟨hW0,hWI⟩:=regular_I5_low_exact_profile c.hExact eta u k src.heta hk src.hI hd' ht' hn hnz a s ha hs h3 hsub' h5 ht2
  have hWG:=regular_I5_retained_W_rank c.hExact G h5 a s ha hs hsub'
  obtain ⟨P,hOrig⟩:=src.semi_low_partial_source he c r ht2
  have hU(i:I)(hi:i∉G):Matrix.vecMul k (T'.U i)=0:=fixedMask_literal_on_plane T' eta k hk Gᶜ (by rw [h5];omega) H hH
    (fun j hj=>hbank j (Finset.mem_compl.mp hj)) (fun j hj=>P.hmask0 j (Finset.mem_compl.mp hj))
    (fun j=>normalized_eval_nonzero T' eta u hn j) hcap i (Finset.mem_compl.mpr hi)
  have hgen':=fixedAxesGeneric_on_gauge src.hm.1 eta hgen
    (pointCapacity_actual_fin3 src.hm.1.reverse.rotate src.hI.le) src.hV c.L c.Li c.R c.Ri c.hL c.hLi c.hR c.hRi
    J0 Gᶜ a s k ha hs hk hc (by rw [h5];omega) hset (fun i hi=>P.hV i (Finset.mem_compl.mp hi))
  have hCross':=fixedCrossAxesGeneric_on_gauge src.hm.1 eta hCross
    (pointCapacity_actual_fin3 src.hm.1.reverse.rotate src.hI.le) src.hV c.L c.Li c.R c.Ri c.hL c.hLi c.hR c.hRi
    J0 Gᶜ a s k ha hs hk hc (by rw [h5];omega) hset (fun i hi=>P.hV i (Finset.mem_compl.mp hi))
  let q:=Module.finrank K (productSpan (partialMaskBank T' eta G) (partialSecondConductor T' eta G))
  have hq:5≤q∧q≤6:=P.hq
  have hl:=P.hl
  have hf:=P.hf
  have hg:=P.hg
  have hsF:=P.hframe
  rw [hOrig] at hg hsF
  rcases fixed_I5_quotient_cases c.hExact eta a s k ha hs hk G h5 h3 hsub' hcap hka hU with he|he
  · obtain ⟨r0,hr0,hquot,hrow,hshare⟩:=he
    by_cases h5q:q=5
    · have hL:Module.finrank K (partialSecondResponseSpace T' eta G P.hB)=5:=hl.trans h5q
      exact False.elim (r.semi_I5_rank_one_quotient_q5_terminal src.heta he' src.hI.le G h5 hg16 P.hB
        a s r0 ha hs ha2 hr0 h3 hsub' hcap hplane hquot hrow hshare P.wf hf P.hzero P.hV hgen' P.hmask hsF h5q hL
        P.hIgen P.hpair P.hVnz hCross' P.hM P.hInj)
    · have h6:q=6:=by omega
      exact False.elim (r.two_quotient_I5_q6_impossible src.heta G h5 hg16 P.hB a k ha hk hquot P.wf P.wg P.hf P.hg
        P.hzero P.hV hgen' P.hmask P.hM P.hIgen P.hVnz P.hframe h6 (hl.trans h6))
  · obtain ⟨E,p,theta,hInd,hp,hpa,hth,hrE,hrInd,hA⟩:=he
    by_cases h5q:q=5
    · exact ⟨⟨P,a,s,ha,hs,hka,h5,hg16,h3,hsub',hW0,hWI,hWG,hU,E,hInd,p,theta,hp,hpa,hth,hrE,hrInd,hA,hgen',hCross',hcap,hplane,h5q,hl.trans h5q⟩,hOrig⟩
    · have h6:q=6:=by omega
      exact False.elim (r.semi_fixed_I5_R2_q6_impossible src.heta he' G hg16 P.hB a s p theta ha hs ha2 h3 hsub'
        E.e E.f E.hef E.heJ E.hfJ E.heG E.hfG E.hcover hInd hp hpa hth P.hmask0 P.hzero P.wf hf P.hV P.hmask hU hA
        P.hIgen P.hVnz hsF h6 (hl.trans h6))

theorem LowAtomNormalizedSource.jordan_fixed_I5_low_reduces_R2_q5
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta u0:Fin 3→K}
    (src:LowAtomNormalizedSource T eta u0) (hgen:FixedAxesGeneric T eta) (hCross:FixedCrossAxesGeneric T eta)
    (hd:Module.finrank K (T.conductorD eta)=2) (he:Module.finrank K (T.conductorE eta)=4) (ht:Module.finrank K (T.secondZ eta)=1)
    (c:RegularGaugeChart T eta) (r:RegularResponseRows c.hExact eta c.z 1 rankOneJordanUnit)
    (h5:((regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 0))ᶜ).card=5)
    (ht2:Module.finrank K (partialSecondConductor (T.gaugePS c.L c.Li c.R c.Ri) eta
      (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 0)))=2)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H≤2)
    (hbank:∀ i∉regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 0),(T.gaugePS c.L c.Li c.R c.Ri).U i∈columnBank H):
    ∃ R:FixedI5R2Q5Source r 0,R.low.wf=restrictedSecondWord (T.gaugePS c.L c.Li c.R c.Ri) eta
      (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 0)) c.z:=by
  classical
  let T':=T.gaugePS c.L c.Li c.R c.Ri
  let k:=unitVec (K:=K) 0
  let G:=regularOutside T' eta k
  let u:=c.Li.transpose.mulVec u0
  have hn:=c.normalized_mask_on_gauge src.hn
  have hnz:=gaugePS_zero_free T eta src.hnz c.L c.Li c.R c.Ri c.hL c.hRi
  have hd':Module.finrank K (T'.conductorD eta)=2:=by rw [c.conductor_eq.1];exact hd
  have he':Module.finrank K (T'.conductorE eta)=4:=by rw [c.conductor_eq.2.1];exact he
  have ht':Module.finrank K (T'.secondZ eta)=1:=by rw [c.conductor_eq.2.2];exact ht
  have hk:k≠0:=unitVec_nonzero 0
  have hcap:=c.evalPointCapacity_on_gauge src.hEvalPoint
  have hplane:=c.evalPlaneCapacity_on_gauge src.hEvalPlane
  have hg16:G.card=16:=by have hh:=Finset.card_compl G;rw [h5,src.hI] at hh;omega
  obtain ⟨J0,⟨hc,a,s,ha,hs,hset⟩,hsub⟩:=src.regular_chart_omitted_atom hd c 0 1 (r.jordan_special_firstrep src.heta)
  have h3:(activeSlice T' (Matrix.vecMulVec a s)).card=3:=hset ▸ hc
  have hsub':activeSlice T' (Matrix.vecMulVec a s)⊆Gᶜ:=hset ▸ hsub
  have ha0:=station_axis_zero_of_subset c.hExact eta u a s hn ha hs h3 0 hsub'
  have hmaskJ:∀ i∈activeSlice T' (Matrix.vecMulVec a s),T'.maskLin eta k i=0:=by
    intro i hi
    by_contra hn
    exact (Finset.mem_compl.mp (hsub' hi)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have ha2:=r.jordan_station_second_nonzero src.heta he' u a s hn ha hs h3 ha0 hmaskJ
  have hka:dotProduct k a=0:=by simpa [k,unitVec,dotProduct_single_one] using ha0
  obtain ⟨hW0,hWI⟩:=regular_I5_low_exact_profile c.hExact eta u k src.heta hk src.hI hd' ht' hn hnz a s ha hs h3 hsub' h5 ht2
  have hWG:=regular_I5_retained_W_rank c.hExact G h5 a s ha hs hsub'
  obtain ⟨P,hOrig⟩:=src.jordan_low_partial_source he c r ht2
  have hU(i:I)(hi:i∉G):Matrix.vecMul k (T'.U i)=0:=fixedMask_literal_on_plane T' eta k hk Gᶜ (by rw [h5];omega) H hH
    (fun j hj=>hbank j (Finset.mem_compl.mp hj)) (fun j hj=>P.hmask0 j (Finset.mem_compl.mp hj))
    (fun j=>normalized_eval_nonzero T' eta u hn j) hcap i (Finset.mem_compl.mpr hi)
  have hgen':=fixedAxesGeneric_on_gauge src.hm.1 eta hgen
    (pointCapacity_actual_fin3 src.hm.1.reverse.rotate src.hI.le) src.hV c.L c.Li c.R c.Ri c.hL c.hLi c.hR c.hRi
    J0 Gᶜ a s k ha hs hk hc (by rw [h5];omega) hset (fun i hi=>P.hV i (Finset.mem_compl.mp hi))
  have hCross':=fixedCrossAxesGeneric_on_gauge src.hm.1 eta hCross
    (pointCapacity_actual_fin3 src.hm.1.reverse.rotate src.hI.le) src.hV c.L c.Li c.R c.Ri c.hL c.hLi c.hR c.hRi
    J0 Gᶜ a s k ha hs hk hc (by rw [h5];omega) hset (fun i hi=>P.hV i (Finset.mem_compl.mp hi))
  let q:=Module.finrank K (productSpan (partialMaskBank T' eta G) (partialSecondConductor T' eta G))
  have hq:5≤q∧q≤6:=P.hq
  have hl:=P.hl
  have hf:=P.hf
  have hg:=P.hg
  have hsF:=P.hframe
  rw [hOrig] at hf hsF
  rcases fixed_I5_quotient_cases c.hExact eta a s k ha hs hk G h5 h3 hsub' hcap hka hU with he|he
  · obtain ⟨r0,hr0,hquot,hrow,hshare⟩:=he
    by_cases h5q:q=5
    · have hL:Module.finrank K (partialSecondResponseSpace T' eta G P.hB)=5:=hl.trans h5q
      exact False.elim (r.jordan_I5_rank_one_quotient_q5_terminal src.heta he' src.hI.le G h5 hg16 P.hB
        a s r0 ha hs ha0 ha2 hr0 h3 hsub' hcap hplane hquot hrow P.wg hg P.hzero P.hV hgen' P.hmask hsF h5q hL
        P.hIgen P.hpair P.hVnz hCross' P.hM P.hInj)
    · have h6:q=6:=by omega
      exact False.elim (r.two_quotient_I5_q6_impossible src.heta G h5 hg16 P.hB a k ha hk hquot P.wf P.wg P.hf P.hg
        P.hzero P.hV hgen' P.hmask P.hM P.hIgen P.hVnz P.hframe h6 (hl.trans h6))
  · obtain ⟨E,p,theta,hInd,hp,hpa,hth,hrE,hrInd,hA⟩:=he
    by_cases h5q:q=5
    · exact ⟨⟨P,a,s,ha,hs,hka,h5,hg16,h3,hsub',hW0,hWI,hWG,hU,E,hInd,p,theta,hp,hpa,hth,hrE,hrInd,hA,hgen',hCross',hcap,hplane,h5q,hl.trans h5q⟩,hOrig⟩
    · have h6:q=6:=by omega
      exact False.elim (r.jordan_fixed_I5_R2_q6_impossible src.heta he' G hg16 P.hB a s p theta ha hs ha0 ha2 h3 hsub'
        E.e E.f E.hef E.heJ E.hfJ E.heG E.hfG E.hcover hInd hp hpa hth P.hmask0 P.hzero P.wg hg P.hV P.hmask hU hA
        P.hIgen P.hVnz hsF h6 (hl.trans h6))

#print axioms LowAtomNormalizedSource.semi_fixed_I5_low_reduces_R2_q5
#print axioms LowAtomNormalizedSource.jordan_fixed_I5_low_reduces_R2_q5
end M3Atoms
