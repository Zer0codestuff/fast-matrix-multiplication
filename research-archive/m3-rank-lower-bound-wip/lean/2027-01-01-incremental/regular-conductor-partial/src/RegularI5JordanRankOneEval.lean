import RegularI5RankOneEvalTerminal
import RegularJordanRulingTerminal
/-! Jordan station rank one is impossible with two independent
extra quotient U factors. A singular ruling word forces all active
responders into the special line. The true word then has singular
binary determinant at the three station directions, contradiction. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.jordan_I5_rank_one_eval_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (R:FixedI5R2Q5Source c 0) (hOrig:R.low.wf=restrictedSecondWord T eta (regularOutside T eta (unitVec 0)) z)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (hRank:let G:=regularOutside T eta (unitVec 0)
      let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes R.low.wf R.low.wg)
      Module.finrank K (L.map (projectedPairEval R.a))≤1)
:False:=by
  classical
  let G:=regularOutside T eta (unitVec 0)
  let a:=R.a
  let s:=R.s
  let p:=R.p
  let k:=unitVec (K:=K) 0
  let J:=activeSlice T (Matrix.vecMulVec a s)
  let wf:=R.low.wf
  let wg:=R.low.wg
  let hB:=R.low.hB
  let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes wf wg)
  let R1:=(partialSecondResponseSpace T eta G hB).map (projectedResponsePair jordanAxes wf wg)
  let R2:=((pairDropRows jordanAxes).comp (partialProbePairAt T eta G hB wf wg R.theta)).range
  have hk:k≠0:=unitVec_nonzero 0
  have hAxes:∀ j:Fin 2,jordanAxes j≠0:=by intro j;fin_cases j <;>decide
  have hCov:∀ j:Fin 3,j=0∨∃ i:Fin 2,jordanAxes i=j:=by intro j;fin_cases j;exact Or.inl rfl;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩
  obtain ⟨b0,hb0,hRuling⟩:=projected_eval_rank_one_right_ruling_general T eta a G jordanAxes 0 hCov wf wg hRank
  let w:=rulingWord T eta G wf wg b0
  have hw:w≠0:=c.rulingWord_nonzero G hB k hk wf wg R.low.hf R.low.hg b0 hb0
  let t:=b0 1•c.f-b0 0•c.g
  have ht:t≠0:=by
    intro hz;apply hb0
    have h0:=congrArg (fun r:Fin 3→K=>dotProduct r c.theta0) hz
    have h1:=congrArg (fun r:Fin 3→K=>dotProduct r c.theta1) hz
    simp [t,sub_dotProduct,smul_dotProduct,c.hf0,c.hf1,c.hg0,c.hg1] at h0 h1
    funext j;fin_cases j <;> simp [h0,h1]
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
  have hdet:∀ theta,(binaryResponseAt T eta G hB w jordanAxes theta).det=0:=by
    apply c.binary_response_station_roots heta G hB w jordanAxes k a s
      (by intro j;simp [k,unitVec,Pi.single_apply,hAxes j]) R.h3 d hdir hpair
    intro i q
    exact hStation (unitVec (jordanAxes q)) i
  have hrowF (u:Fin 3→K):Matrix.vecMul (unitVec 1) (PartialRep T eta G hB u wf).val=u 1•c.f:=by
    change Matrix.vecMul (unitVec 1) (PartialRep T eta G hB u R.low.wf).val=_
    rw [hOrig]
    change Matrix.vecMul (unitVec 1) (PartialRep T eta G hB u ⟨supportRestrict G z.val,partialSecondConductor_restrict T eta G z⟩).val=_
    rw [partialRep_restrict_original_word h eta G hB u z,c.hform,Matrix.vecMul_add,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec,Matrix.one_mulVec]
    have he:dotProduct (unitVec 1) ((rankOneJordanUnit (K:=K)).mulVec u)=0:=by
      rw [show (rankOneJordanUnit (K:=K))=Matrix.vecMulVec (unitVec 0) (unitVec 1) from rfl,Matrix.vecMulVec_mulVec]
      simp [unitVec,dotProduct_single_one,dotProduct_smul]
    rw [he,zero_smul,add_zero]
    simp [unitVec,dotProduct_single_one]
  have hrowW(u:Fin 3→K):Matrix.vecMul (unitVec 1) (PartialRep T eta G hB u w).val=u 1•t:=by
    change Matrix.vecMul (unitVec 1) (PartialRep T eta G hB u (b0 1•wf-b0 0•wg)).val=_
    rw [map_sub,map_smul,map_smul]
    change Matrix.vecMul (unitVec 1) (b0 1•(PartialRep T eta G hB u wf).val-b0 0•(PartialRep T eta G hB u wg).val)=_
    rw [Matrix.vecMul_sub,Matrix.vecMul_smul,Matrix.vecMul_smul,hrowF,c.jordan_special_compat_rowone heta he G hB wg c.g R.low.hg R.low.hmask0 (R.low.hzero wg) u]
    simp [t,smul_sub,smul_smul,mul_comm]
  let r2:Fin 3→K:=fun q=>(PartialRep T eta G hB (unitVec 2) w).val 2 q
  have hProd (theta:Fin 3→K):dotProduct t theta*dotProduct r2 theta=0:=by
    have hh:=hdet theta
    change (binaryResponseAt T eta G hB w jordanAxes theta).det=0 at hh
    have h00:binaryResponseAt T eta G hB w jordanAxes theta 0 0=dotProduct t theta:=by
      have he:=hrowW (unitVec 1)
      simp [unitVec,Matrix.single_one_vecMul,Matrix.row_apply] at he
      change dotProduct ((PartialRep T eta G hB (Pi.single 1 1) w).val.row 1) theta=_
      rwa [he]
    have h01:binaryResponseAt T eta G hB w jordanAxes theta 0 1=0:=by
      have he:=hrowW (unitVec 2)
      simp [unitVec,Matrix.single_one_vecMul,Matrix.row_apply] at he
      change dotProduct ((PartialRep T eta G hB (Pi.single 2 1) w).val.row 1) theta=0
      rw [he,zero_dotProduct]
    have h11:binaryResponseAt T eta G hB w jordanAxes theta 1 1=dotProduct r2 theta:=rfl
    rw [Matrix.det_fin_two,h00,h01,h11,zero_mul,sub_zero] at hh
    exact hh
  have hz2:r2=0:=dotProduct_product_zero_right t r2 ht hProd
  have hB2:(PartialRep T eta G hB (unitVec 2) w).val∈pointBank k:=by
    intro q
    have h1:=congrFun (hrowW (unitVec 2)) q
    have h2:=congrFun hz2 q
    refine Submodule.mem_span_singleton.mpr ⟨(PartialRep T eta G hB (unitVec 2) w).val 0 q,?_⟩
    funext p
    fin_cases p
    · simp [k,unitVec]
    · simpa [k,unitVec,Matrix.single_one_vecMul,Matrix.row_apply] using h1.symm
    · simpa [k,unitVec,r2] using h2.symm
  have hB0:(PartialRep T eta G hB k w).val∈pointBank k:=by
    change (PartialRep T eta G hB k (b0 1•wf-b0 0•wg)).val∈pointBank k
    rw [map_sub,map_smul,map_smul]
    change b0 1•(PartialRep T eta G hB k wf).val-b0 0•(PartialRep T eta G hB k wg).val∈pointBank k
    rw [R.low.hf,R.low.hg]
    apply Submodule.sub_mem
    · apply Submodule.smul_mem
      intro q
      exact Submodule.mem_span_singleton.mpr ⟨c.f q,by funext p;simp [Pi.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,k,mul_comm]⟩
    · apply Submodule.smul_mem
      intro q
      exact Submodule.mem_span_singleton.mpr ⟨c.g q,by funext p;simp [Pi.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,k,mul_comm]⟩
  have hnot:unitVec (K:=K) 2∉K∙k:=by
    intro hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
    have he:=congrFun ht 2
    simp [k,unitVec] at he
  have hGroup(i:G)(hb:partialWordVector T eta G wf wg i≠0):(T.W i.val).mulVec a∈K∙k:=by
    rcases hRuling i with hL|hB0'
    · exact hL
    · have hwi:w.val i=0:=rulingWord_eval_zero T eta G wf wg b0 i hB0'
      have hVi:=c.special_two_rows_inactive_literal heta G hB a k (unitVec_nonzero 0) R.hgen w (R.low.hInj w hw) k (unitVec 2) (unitVec_nonzero 0) hnot hB0 hB2 i hwi
      have he:=c.partial_special_projective_values G hB k k wf wg R.low.hf R.low.hg i
      rw [hVi,map_zero] at he
      exact False.elim (hb ((smul_eq_zero.mp he).resolve_left (R.low.hmask i.val i.property)))
  have hStationF(u:Fin 3→K)(j:J):
      (PartialRep T eta G hB u wf).val.mulVec (d j)∈(K∙k)⊔(K∙(T.W j.val).mulVec a):=by
    apply station_response_plane_of_station_native a s k R.ha b d (fun i=>(hbd i).1) hrecip
    intro r' hr'
    apply two_extra_station_native h a s k R.ha R.hs G J rfl R.h3 R.hsub
      R.extras.e R.extras.f R.extras.hef R.extras.heJ R.extras.hfJ R.extras.heG R.extras.hfG R.extras.hcover R.hind
    · intro r hr i hi
      by_cases hw0:partialWordVector T eta G wf wg ⟨i,hi⟩=0
      · have he':wf.val ⟨i,hi⟩=0:=congrFun hw0 0
        rw [partialRep_beta T eta G hB u wf ⟨i,hi⟩,he',mul_zero,mul_zero]
      · rw [gamma_zero_of_Wa_line T a r k i hr (hGroup ⟨i,hi⟩ hw0),zero_mul]
    · exact hr'
  have hdetF:=c.binary_response_station_roots heta G hB wf jordanAxes k a s
    (by intro j;simp [k,unitVec,Pi.single_apply,hAxes j]) R.h3 d hdir hpair
    (fun i q=>hStationF (unitVec (jordanAxes q)) i)
  have heF:binaryResponseAt T eta G hB wf jordanAxes c.theta0=1:=by
    ext p q
    change ((PartialRep T eta G hB (unitVec (jordanAxes q)) wf).val.mulVec c.theta0) (jordanAxes p)=_
    have hW:=hOrig
    change wf=restrictedSecondWord T eta G z at hW
    rw [hW,c.jordan_true_probe_eval G hB c.theta0 _,c.hf0,c.hg0,one_smul,zero_smul,add_zero]
    fin_cases p <;> fin_cases q <;> simp [jordanAxes,unitVec,Matrix.one_apply]
  have hh:=hdetF c.theta0
  rw [heF,Matrix.det_one] at hh
  exact one_ne_zero hh

#print axioms RegularResponseRows.jordan_I5_rank_one_eval_impossible
end M3Atoms
