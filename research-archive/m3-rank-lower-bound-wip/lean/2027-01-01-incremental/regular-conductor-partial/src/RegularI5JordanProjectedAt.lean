import RegularI5ProjectedResponseAt
/-! Full Jordan q6 projected response has rank two at every inner
direction transverse to eta. The true response and the other word's
row-one identity suffice, without Jordan normal-form classification. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.jordan_true_probe_eval
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (theta u:Fin 3→K):
    (PartialRep T eta G hB u (restrictedSecondWord T eta G z)).val.mulVec theta=
      dotProduct c.f theta•u+dotProduct c.g theta•(u 1•unitVec 0):=by
  change (PartialRep T eta G hB u ⟨supportRestrict G z.val,partialSecondConductor_restrict T eta G z⟩).val.mulVec theta=_
  rw [partialRep_restrict_original_word h,c.hform,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,
    op_smul_eq_smul,op_smul_eq_smul,Matrix.one_mulVec]
  have hN:rankOneJordanUnit.mulVec u=u 1•unitVec 0:=by
    rw [show (rankOneJordanUnit (K:=K))=Matrix.vecMulVec (unitVec 0) (unitVec 1) from rfl,Matrix.vecMulVec_mulVec]
    simp [unitVec,dotProduct_single_one,op_smul_eq_smul]
  rw [hN]

theorem RegularResponseRows.jordan_full_projected_probe_rank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit) (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (hmask:∀ i∉G,T.maskLin eta (unitVec 0) i=0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 0) w).val i=0)
    (wg:partialSecondConductor T eta G)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•restrictedSecondWord T eta G z+y•wg)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=6)
    (theta:Fin 3→K) (htheta:theta∉K∙eta):
    2≤Module.finrank K ((pairDropRows jordanAxes).comp (partialProbePairAt T eta G hB (restrictedSecondWord T eta G z) wg theta)).range:=by
  let wf:=restrictedSecondWord T eta G z
  let F:=partialProbePairAt T eta G hB wf wg theta
  let D:=pairDropRows (K:=K) jordanAxes
  have hi:=c.full_partial_probe_pair_injective heta G hB wf wg hframe hl theta htheta
  let f:=dotProduct c.f theta
  let g:=dotProduct c.g theta
  have hNZ:f≠0∨g≠0:=by
    by_contra! hz
    apply htheta
    rw [←c.project_ker heta]
    apply LinearMap.mem_ker.mpr
    funext j
    fin_cases j
    · exact hz.1
    · exact hz.2
  have hker:(D.comp F).ker≤K∙unitVec 0:=by
    intro u hu
    have hh:=LinearMap.mem_ker.mp hu
    have hf1:((PartialRep T eta G hB u wf).val.mulVec theta) 1=0:=congrFun (congrFun hh 0) 0
    have hf2:((PartialRep T eta G hB u wf).val.mulVec theta) 2=0:=congrFun (congrFun hh 1) 0
    have hg1:((PartialRep T eta G hB u wg).val.mulVec theta) 1=0:=congrFun (congrFun hh 0) 1
    have hg2:((PartialRep T eta G hB u wg).val.mulVec theta) 2=0:=congrFun (congrFun hh 1) 1
    have htrue:=c.jordan_true_probe_eval G hB theta u
    change (PartialRep T eta G hB u wf).val.mulVec theta=f•u+g•(u 1•unitVec 0) at htrue
    by_cases hz:f=0
    · have hgne:g≠0:=hNZ.resolve_left (fun hn=>hn hz)
      have hrow:=c.jordan_special_compat_rowone heta he G hB wg c.g hg hmask (hzero wg) u
      have hx:=congrArg (fun r:Fin 3→K=>dotProduct r theta) hrow
      rw [←Matrix.dotProduct_mulVec,smul_dotProduct,smul_eq_mul] at hx
      have hx':u 1*g=0:=by
        change dotProduct (unitVec 1) ((PartialRep T eta G hB u wg).val.mulVec theta)=u 1*g at hx
        simpa [unitVec,dotProduct_single_one,hg1] using hx.symm
      have hu1:u 1=0:=(mul_eq_zero.mp hx').resolve_right hgne
      have huF:(PartialRep T eta G hB u wf).val.mulVec theta=0:=by rw [htrue,hz,hu1,zero_smul,zero_smul,smul_zero,zero_add]
      let b:=((PartialRep T eta G hB u wg).val.mulVec theta) 0
      have huG:(PartialRep T eta G hB u wg).val.mulVec theta=b•unitVec 0:=by
        funext j;fin_cases j <;>simp [b,unitVec,hg1,hg2]
      have hF0:F (unitVec 0)=(0,g•unitVec 0):=by
        apply Prod.ext
        · change (PartialRep T eta G hB (unitVec 0) wf).val.mulVec theta=0
          rw [c.jordan_original_special_point G hB,Matrix.vecMulVec_mulVec,op_smul_eq_smul]
          change f•(unitVec (K:=K) 0)=0
          rw [hz,zero_smul]
        · change (PartialRep T eta G hB (unitVec 0) wg).val.mulVec theta=g•unitVec 0
          rw [hg,Matrix.vecMulVec_mulVec,op_smul_eq_smul]
      have huFpair:F u=F ((b/g)•unitVec 0):=by
        rw [map_smul,hF0]
        apply Prod.ext
        · change (PartialRep T eta G hB u wf).val.mulVec theta=(b/g)•(0:Fin 3→K)
          rw [smul_zero]
          exact huF
        · change (PartialRep T eta G hB u wg).val.mulVec theta=(b/g)•(g•unitVec 0)
          rw [huG,smul_smul,div_mul_cancel₀ _ hgne]
      exact Submodule.mem_span_singleton.mpr ⟨b/g,(hi huFpair).symm⟩
    · have hu1:u 1=0:=by
        have hh:=congrFun htrue 1
        rw [hf1] at hh
        have hh':f*u 1=0:=by simpa [unitVec,Pi.smul_apply,smul_eq_mul] using hh.symm
        exact (mul_eq_zero.mp hh').resolve_left hz
      have hu2:u 2=0:=by
        have hh:=congrFun htrue 2
        rw [hf2] at hh
        have hh':f*u 2=0:=by simpa [unitVec,Pi.smul_apply,smul_eq_mul] using hh.symm
        exact (mul_eq_zero.mp hh').resolve_left hz
      exact Submodule.mem_span_singleton.mpr ⟨u 0,by funext j;fin_cases j <;>simp [unitVec,hu1,hu2]⟩
  have hk:=Submodule.finrank_mono hker
  rw [finrank_span_singleton (unitVec_nonzero 0)] at hk
  have hdim:=(D.comp F).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  change 2≤Module.finrank K (D.comp F).range
  omega

#print axioms RegularResponseRows.jordan_true_probe_eval
#print axioms RegularResponseRows.jordan_full_projected_probe_rank
end M3Atoms
