import RegularSemiBinaryTerminal
import RegularJordanRulingTerminal
import RegularI5ProjectedBank
import RegularQLRank
import RegularSpecialPairCompat
/-! Full partial product gives an injective two-word response at any
fixed inner vector outside the source line. This supplies the two
nonspecial output dimensions for the fixed I5 projected bank. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

noncomputable def partialProbePairAt
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G) (theta:Fin 3→K):
    (Fin 3→K)→ₗ[K]((Fin 3→K)×(Fin 3→K)) where
  toFun u:=(partialProbeMap T eta G hB wf theta u,partialProbeMap T eta G hB wg theta u)
  map_add' u v:=by simp [map_add]
  map_smul' t u:=by simp [map_smul]

def pairDropRows (axes:Fin 2→Fin 3):((Fin 3→K)×(Fin 3→K))→ₗ[K]Matrix (Fin 2) (Fin 2) K where
  toFun x:=fun i j=>if j=0 then x.1 (axes i) else x.2 (axes i)
  map_add' x y:=by ext i j;fin_cases j <;>rfl
  map_smul' t x:=by ext i j;fin_cases j <;>rfl

theorem partialProbePairAt_projected_apply
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (axes:Fin 2→Fin 3) (wf wg:partialSecondConductor T eta G) (theta u:Fin 3→K):
    pairDropRows axes (partialProbePairAt T eta G hB wf wg theta u)=
      projectedResponsePair axes wf wg (partialSecondResponse T eta G hB u theta):=by
  ext i j
  fin_cases j <;> rfl

theorem RegularResponseRows.full_partial_probe_pair_injective
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y) (heta:eta≠0)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G) (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=6)
    (theta:Fin 3→K) (htheta:theta∉K∙eta):
    Function.Injective (partialProbePairAt T eta G hB wf wg theta):=by
  let F:=pairBlock
    (partialProbeMap T eta G hB wf c.theta0) (partialProbeMap T eta G hB wf c.theta1)
    (partialProbeMap T eta G hB wg c.theta0) (partialProbeMap T eta G hB wg c.theta1)
  have hdim:=c.partial_response_transposed_span heta G hB wf wg hframe
  rw [hl] at hdim
  change 6=Module.finrank K F.range at hdim
  have hh:=F.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  have hFinj:Function.Injective F:=LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  let a:=dotProduct c.f theta
  let b:=dotProduct c.g theta
  have hne:a≠0∨b≠0:=by
    by_contra! hz
    apply htheta
    rw [←c.project_ker heta]
    apply LinearMap.mem_ker.mpr
    funext j
    fin_cases j
    · exact hz.1
    · exact hz.2
  obtain ⟨t,ht⟩:=c.physical_probe_decompose heta theta
  have hp (w:partialSecondConductor T eta G)(u:Fin 3→K):
      partialProbeMap T eta G hB w c.theta0 (a•u)+partialProbeMap T eta G hB w c.theta1 (b•u)=
        partialProbeMap T eta G hB w theta u:=by
    rw [map_smul,map_smul,partialProbeMap_apply,partialProbeMap_apply,partialProbeMap_apply]
    conv_rhs=>rw [ht,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,partialRep_input_zero]
    simp [a,b]
  have hF(u:Fin 3→K):F (a•u,b•u)=partialProbePairAt T eta G hB wf wg theta u:=by
    apply Prod.ext
    · exact hp wf u
    · exact hp wg u
  intro u v he
  rw [←hF,←hF] at he
  have hh:=hFinj he
  rcases hne with hA|hB'
  · funext j; exact mul_left_cancel₀ hA (congrFun (congrArg Prod.fst hh) j)
  · funext j; exact mul_left_cancel₀ hB' (congrFun (congrArg Prod.snd hh) j)

theorem RegularResponseRows.semi_full_projected_probe_rank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit) (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (hmask:∀ i∉G,T.maskLin eta (unitVec 2) i=0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 2) w).val i=0)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hg:(PartialRep T eta G hB (unitVec 2) wg).val=Matrix.vecMulVec (unitVec 2) c.g)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=6)
    (theta:Fin 3→K) (htheta:theta∉K∙eta):
    2≤Module.finrank K ((pairDropRows semiAxes).comp (partialProbePairAt T eta G hB wf wg theta)).range:=by
  let H:=(dotLin (unitVec (K:=K) 2)).ker
  have hH:Module.finrank K H=2:=dotLin_kernel_finrank_two _ (unitVec_nonzero 2)
  let F:=partialProbePairAt T eta G hB wf wg theta
  let D:=pairDropRows (K:=K) semiAxes
  have hi:=c.full_partial_probe_pair_injective heta G hB wf wg hframe hl theta htheta
  have hrow(u:H)(w:partialSecondConductor T eta G)(r:Fin 3→K)
      (hw:(PartialRep T eta G hB (unitVec 2) w).val=Matrix.vecMulVec (unitVec 2) r):
      ((PartialRep T eta G hB u.val w).val.mulVec theta) 2=0:=by
    have hu:u.val 2=0:=by simpa [unitVec,dotProduct_single_one] using (show dotProduct (unitVec 2) u.val=0 from u.property)
    have hh:=c.semi_special_compat_rowtwo heta he G hB w r hw hmask (hzero w) u.val
    rw [hu,zero_smul] at hh
    have hh':dotProduct (unitVec 2) ((PartialRep T eta G hB u.val w).val.mulVec theta)=0:=by
      rw [Matrix.dotProduct_mulVec,hh,zero_dotProduct]
    simpa [unitVec,dotProduct_single_one] using hh'
  have hInj:Function.Injective ((D.comp F).domRestrict H):=by
    intro u v heq
    apply Subtype.ext
    apply hi
    apply Prod.ext
    · funext p
      fin_cases p
      · exact congrFun (congrFun heq 0) 0
      · exact congrFun (congrFun heq 1) 0
      · exact (hrow u wf c.f hf).trans (hrow v wf c.f hf).symm
    · funext p
      fin_cases p
      · exact congrFun (congrFun heq 0) 1
      · exact congrFun (congrFun heq 1) 1
      · exact (hrow u wg c.g hg).trans (hrow v wg c.g hg).symm
  have hd:=Submodule.finrank_mono (LinearMap.range_domRestrict_le_range (D.comp F) H)
  rw [LinearMap.finrank_range_of_inj hInj,hH] at hd
  exact hd

#print axioms RegularResponseRows.full_partial_probe_pair_injective
#print axioms RegularResponseRows.semi_full_projected_probe_rank
end M3Atoms
