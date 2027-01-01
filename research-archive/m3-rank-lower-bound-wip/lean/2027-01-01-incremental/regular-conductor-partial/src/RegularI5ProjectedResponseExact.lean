import RegularI5FixedR2Projection
/-! For q=l5 the projected geometric response has dimension exactly
three, not just at least three. The two special-input evaluations at
theta0,theta1 lie in its kernel and are independent. If the true
response has nonzero f at an inner probe, its binary restriction is
already rank2. These guards hold for either regular gauge. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.projected_response_rank_exact_three
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (axes:Fin 2→Fin 3) (j:Fin 3)
    (hcover:∀ p:Fin 3,p=j∨∃ i,axes i=p) (haxes:∀ p,axes p≠j)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec j) wf).val=Matrix.vecMulVec (unitVec j) c.f)
    (hg:(PartialRep T eta G hB (unitVec j) wg).val=Matrix.vecMulVec (unitVec j) c.g)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=5):
    Module.finrank K ((partialSecondResponseSpace T eta G hB).map (projectedResponsePair axes wf wg))=3:=by
  let R:=partialSecondResponseSpace T eta G hB
  let D:=(projectedResponsePair (K:=K) axes wf wg).domRestrict R
  let k:=unitVec (K:=K) j
  let x:=partialSecondResponse T eta G hB k c.theta0
  let y:=partialSecondResponse T eta G hB k c.theta1
  have hx:x∈R:=Submodule.subset_span ⟨(k,c.theta0),rfl⟩
  have hy:y∈R:=Submodule.subset_span ⟨(k,c.theta1),rfl⟩
  have hxf:x wf=k:=by change (PartialRep T eta G hB k wf).val.mulVec c.theta0=_;rw [hf,Matrix.vecMulVec_mulVec,c.hf0,op_smul_eq_smul,one_smul]
  have hxg:x wg=0:=by change (PartialRep T eta G hB k wg).val.mulVec c.theta0=_;rw [hg,Matrix.vecMulVec_mulVec,c.hg0,op_smul_eq_smul,zero_smul]
  have hyf:y wf=0:=by change (PartialRep T eta G hB k wf).val.mulVec c.theta1=_;rw [hf,Matrix.vecMulVec_mulVec,c.hf1,op_smul_eq_smul,zero_smul]
  have hyg:y wg=k:=by change (PartialRep T eta G hB k wg).val.mulVec c.theta1=_;rw [hg,Matrix.vecMulVec_mulVec,c.hg1,op_smul_eq_smul,one_smul]
  have hxD:(⟨x,hx⟩:R)∈D.ker:=by
    apply LinearMap.mem_ker.mpr
    ext p q
    fin_cases q
    · change x wf (axes p)=0
      rw [hxf];simp [k,unitVec,Pi.single_apply,haxes p]
    · change x wg (axes p)=0
      rw [hxg];rfl
  have hyD:(⟨y,hy⟩:R)∈D.ker:=by
    apply LinearMap.mem_ker.mpr
    ext p q
    fin_cases q
    · change y wf (axes p)=0
      rw [hyf];rfl
    · change y wg (axes p)=0
      rw [hyg];simp [k,unitVec,Pi.single_apply,haxes p]
  let L:(Fin 2→K)→ₗ[K]R:={
    toFun t:=t 0•⟨x,hx⟩+t 1•⟨y,hy⟩
    map_add' u v:=by simp [Pi.add_apply,add_smul];abel
    map_smul' t v:=by simp [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul]}
  have hL:L.range≤D.ker:=by
    rintro _ ⟨t,rfl⟩
    exact D.ker.add_mem (D.ker.smul_mem _ hxD) (D.ker.smul_mem _ hyD)
  have hi:Function.Injective L:=by
    intro u v he
    have hh:=congrArg Subtype.val he
    change u 0•x+u 1•y=v 0•x+v 1•y at hh
    have hf':=(congrArg (fun F:partialSecondConductor T eta G→ₗ[K](Fin 3→K)=>F wf j) hh)
    have hg':=(congrArg (fun F:partialSecondConductor T eta G→ₗ[K](Fin 3→K)=>F wg j) hh)
    funext p
    fin_cases p
    · simpa [LinearMap.add_apply,LinearMap.smul_apply,hxf,hyf,k,unitVec,Pi.add_apply,Pi.smul_apply,Pi.single_apply] using hf'
    · simpa [LinearMap.add_apply,LinearMap.smul_apply,hxg,hyg,k,unitVec,Pi.add_apply,Pi.smul_apply,Pi.single_apply] using hg'
  have hker:=Submodule.finrank_mono hL
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hker
  have hUp:=projected_response_pair_rank_budget R axes j wf wg hcover hframe
  letI : Module.Free K R:=Module.Free.of_divisionRing K R
  have hdim:=LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=R) (V₂:=Matrix (Fin 2) (Fin 2) K) D
  rw [LinearMap.range_domRestrict] at hdim
  change Module.finrank K R=5 at hl
  change Module.finrank K R≤Module.finrank K (R.map (projectedResponsePair axes wf wg))+2 at hUp
  change 2≤Module.finrank K D.ker at hker
  change Module.finrank K (R.map (projectedResponsePair axes wf wg))=3
  change Module.finrank K (R.map (projectedResponsePair axes wf wg))+Module.finrank K D.ker=Module.finrank K R at hdim
  omega

theorem RegularResponseRows.semi_true_projected_probe_rank_two
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (wf:partialSecondConductor T eta G)
    (theta:Fin 3→K) (hF:dotProduct c.f theta≠0):
    2≤Module.finrank K ((pairDropRows semiAxes).comp (partialProbePairAt T eta G hB wf (restrictedSecondWord T eta G z) theta)).range:=by
  let wg:=restrictedSecondWord T eta G z
  let H:=(dotLin (unitVec (K:=K) 2)).ker
  let F:=(pairDropRows semiAxes).comp (partialProbePairAt T eta G hB wf wg theta)
  have hdim:Module.finrank K H=2:=dotLin_kernel_finrank_two _ (unitVec_nonzero 2)
  have h2(u:H):u.val 2=0:=by simpa [unitVec,dotProduct_single_one] using (show dotProduct (unitVec 2) u.val=0 from u.property)
  have hform(u:H): (PartialRep T eta G hB u.val wg).val.mulVec theta=dotProduct c.f theta•u.val:=by
    change (PartialRep T eta G hB u.val ⟨supportRestrict G z.val,partialSecondConductor_restrict T eta G z⟩).val.mulVec theta=_
    rw [partialRep_restrict_original_word h,c.hform,regularSemiPlane_mulVec_of_two_zero u.val (h2 u),rankOneDiagonalUnit_mulVec,h2,zero_smul,
      Matrix.zero_vecMulVec,add_zero,Matrix.vecMulVec_mulVec,op_smul_eq_smul]
  have hi:Function.Injective (F.domRestrict H):=by
    intro u v he
    apply Subtype.ext
    have h0:=congrFun (congrFun he 0) 1
    have h1:=congrFun (congrFun he 1) 1
    change ((PartialRep T eta G hB u.val wg).val.mulVec theta) 0=((PartialRep T eta G hB v.val wg).val.mulVec theta) 0 at h0
    change ((PartialRep T eta G hB u.val wg).val.mulVec theta) 1=((PartialRep T eta G hB v.val wg).val.mulVec theta) 1 at h1
    rw [hform,hform] at h0 h1
    funext j
    fin_cases j
    · exact mul_left_cancel₀ hF h0
    · exact mul_left_cancel₀ hF h1
    · exact (h2 u).trans (h2 v).symm
  have hd:=Submodule.finrank_mono (LinearMap.range_domRestrict_le_range F H)
  rw [LinearMap.finrank_range_of_inj hi,hdim] at hd
  exact hd

theorem RegularResponseRows.jordan_true_projected_probe_rank_two
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (wg:partialSecondConductor T eta G)
    (theta:Fin 3→K) (hF:dotProduct c.f theta≠0):
    2≤Module.finrank K ((pairDropRows jordanAxes).comp (partialProbePairAt T eta G hB (restrictedSecondWord T eta G z) wg theta)).range:=by
  let wf:=restrictedSecondWord T eta G z
  let H:=(dotLin (unitVec (K:=K) 0)).ker
  let F:=(pairDropRows jordanAxes).comp (partialProbePairAt T eta G hB wf wg theta)
  have hdim:Module.finrank K H=2:=dotLin_kernel_finrank_two _ (unitVec_nonzero 0)
  have h0(u:H):u.val 0=0:=by simpa [unitVec,dotProduct_single_one] using (show dotProduct (unitVec 0) u.val=0 from u.property)
  have hi:Function.Injective (F.domRestrict H):=by
    intro u v he
    apply Subtype.ext
    have h1:=congrFun (congrFun he 0) 0
    have h2:=congrFun (congrFun he 1) 0
    change ((PartialRep T eta G hB u.val wf).val.mulVec theta) 1=((PartialRep T eta G hB v.val wf).val.mulVec theta) 1 at h1
    change ((PartialRep T eta G hB u.val wf).val.mulVec theta) 2=((PartialRep T eta G hB v.val wf).val.mulVec theta) 2 at h2
    rw [c.jordan_true_probe_eval G hB,c.jordan_true_probe_eval G hB] at h1 h2
    funext j
    fin_cases j
    · exact (h0 u).trans (h0 v).symm
    · exact mul_left_cancel₀ hF (by simpa [Pi.add_apply,Pi.smul_apply,unitVec,smul_eq_mul] using h1)
    · exact mul_left_cancel₀ hF (by simpa [Pi.add_apply,Pi.smul_apply,unitVec,smul_eq_mul] using h2)
  have hd:=Submodule.finrank_mono (LinearMap.range_domRestrict_le_range F H)
  rw [LinearMap.finrank_range_of_inj hi,hdim] at hd
  exact hd

#print axioms RegularResponseRows.projected_response_rank_exact_three
#print axioms RegularResponseRows.semi_true_projected_probe_rank_two
#print axioms RegularResponseRows.jordan_true_projected_probe_rank_two
end M3Atoms
