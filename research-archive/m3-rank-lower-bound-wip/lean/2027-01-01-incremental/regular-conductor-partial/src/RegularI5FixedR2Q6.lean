import RegularI5FixedR2Ruling
/-! Full fixed R2 q6 closure: response bank rank budget 7, projected
response rank≥4, fixed transverse-probe projected rank≥2, hence
evaluation at the station column rank≤1. Then station-only binary
ruling contradicts regular q6. All assumptions are exact literal
support/quotient and physical response guards. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.fixed_I5_full_eval_rank_one
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y)
    (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (a v theta:Fin 3→K) (axes:Fin 2→Fin 3) (j:Fin 3)
    (hcoverAxes:∀ p:Fin 3,p=j∨∃ i,axes i=p) (haxes:∀ p,axes p≠j)
    (hvk:v∉K∙unitVec j) (hka:dotProduct (unitVec j) a=0) (hva:dotProduct v a=0)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec j) wf).val=Matrix.vecMulVec (unitVec j) c.f)
    (hg:(PartialRep T eta G hB (unitVec j) wg).val=Matrix.vecMulVec (unitVec j) c.g)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec j)=0) (hm:∀ i∈G,T.maskLin eta (unitVec j) i≠0)
    (hU:∀ i∉G,Matrix.vecMul (unitVec j) (T.U i)=0)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta v) i=0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=6)
    (hR2:2≤Module.finrank K ((pairDropRows axes).comp (partialProbePairAt T eta G hB wf wg theta)).range):
    Module.finrank K (((partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg)).map (projectedPairEval a))≤1:=by
  have hL:=c.projected_I5_bank_rank_le_seven G hG hB axes (unitVec j) (unitVec_nonzero j)
    (by intro p;simp [unitVec,Pi.single_apply,haxes p]) wf wg hf hg hV hm
  have hR1:=projected_response_pair_rank_budget (partialSecondResponseSpace T eta G hB) axes j wf wg hcoverAxes hframe
  rw [hl] at hR1
  have hP:=fixed_I5_projected_rank_budget h eta a (unitVec j) v theta (unitVec_nonzero j)
    hvk hka hva G hB axes wf wg hU hA
  omega

theorem RegularResponseRows.semi_fixed_I5_R2_q6_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit) (heta:eta≠0)
    (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (a s v theta:Fin 3→K) (ha:a≠0) (hs:s≠0) (ha2:a 2=0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (e f:I) (hef:e≠f)
    (heJ:e∉activeSlice T (Matrix.vecMulVec a s)) (hfJ:f∉activeSlice T (Matrix.vecMulVec a s))
    (heG:e∉G) (hfG:f∉G)
    (hcover:∀ i∉G,i≠e→i≠f→i∈activeSlice T (Matrix.vecMulVec a s))
    (hind:LinearIndependent K ![(pointBank a).mkQ (T.U e),(pointBank a).mkQ (T.U f)])
    (hvk:v∉K∙unitVec 2) (hva:dotProduct v a=0) (htheta:theta∉K∙eta)
    (hmask:∀ i∉G,T.maskLin eta (unitVec 2) i=0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 2) w).val i=0)
    (wf:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec 2)=0) (hm:∀ i∈G,T.maskLin eta (unitVec 2) i≠0)
    (hU:∀ i∉G,Matrix.vecMul (unitVec 2) (T.U i)=0)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta v) i=0)
    (hIgen:InactiveColumnGeneric T.V eta) (hVnz:∀ i,T.V i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•restrictedSecondWord T eta G z)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=6)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=6):False:=by
  let wg:=restrictedSecondWord T eta G z
  have hg:=c.semi_original_special_point G hB
  have hR2:=c.semi_full_projected_probe_rank heta he G hB hmask hzero wf wg hf hg hframe hl theta htheta
  have hAxes:∀ p:Fin 2,semiAxes p≠2:=by intro p;fin_cases p <;> decide
  have hCov:∀ p:Fin 3,p=2∨∃ i:Fin 2,semiAxes i=p:=by intro p;fin_cases p;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩;exact Or.inl rfl
  have hka:dotProduct (unitVec (K:=K) 2) a=0:=by simpa [unitVec,dotProduct_single_one] using ha2
  have hL:=c.fixed_I5_full_eval_rank_one G hG hB a v theta semiAxes 2 hCov hAxes hvk hka hva wf wg hf hg hV hm hU hA hframe hl hR2
  obtain ⟨w,hw,hdet⟩:=c.fixed_I5_rank_one_eval_ruling heta G hG hB a s ha hs h3 hsub e f hef heJ hfJ heG hfG hcover hind
    semiAxes 2 hAxes hCov wf wg hf hg hIgen hVnz hframe hq hL
  exact c.semi_q6_nonzero_word_has_binary_regular_probe heta he G hB hmask hzero wf hf hframe hl w hw hdet

theorem RegularResponseRows.jordan_fixed_I5_R2_q6_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit) (heta:eta≠0)
    (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (a s v theta:Fin 3→K) (ha:a≠0) (hs:s≠0) (ha0:a 0=0) (ha2:a 2≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (e f:I) (hef:e≠f)
    (heJ:e∉activeSlice T (Matrix.vecMulVec a s)) (hfJ:f∉activeSlice T (Matrix.vecMulVec a s))
    (heG:e∉G) (hfG:f∉G)
    (hcover:∀ i∉G,i≠e→i≠f→i∈activeSlice T (Matrix.vecMulVec a s))
    (hind:LinearIndependent K ![(pointBank a).mkQ (T.U e),(pointBank a).mkQ (T.U f)])
    (hvk:v∉K∙unitVec 0) (hva:dotProduct v a=0) (htheta:theta∉K∙eta)
    (hmask:∀ i∉G,T.maskLin eta (unitVec 0) i=0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 0) w).val i=0)
    (wg:partialSecondConductor T eta G)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec 0)=0) (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0)
    (hU:∀ i∉G,Matrix.vecMul (unitVec 0) (T.U i)=0)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta v) i=0)
    (hIgen:InactiveColumnGeneric T.V eta) (hVnz:∀ i,T.V i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•restrictedSecondWord T eta G z+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=6)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=6):False:=by
  let wf:=restrictedSecondWord T eta G z
  have hf:=c.jordan_original_special_point G hB
  have hR2:=c.jordan_full_projected_probe_rank heta he G hB hmask hzero wg hg hframe hl theta htheta
  have hAxes:∀ p:Fin 2,jordanAxes p≠0:=by intro p;fin_cases p <;> decide
  have hCov:∀ p:Fin 3,p=0∨∃ i:Fin 2,jordanAxes i=p:=by intro p;fin_cases p;exact Or.inl rfl;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩
  have hka:dotProduct (unitVec (K:=K) 0) a=0:=by simpa [unitVec,dotProduct_single_one] using ha0
  have hL:=c.fixed_I5_full_eval_rank_one G hG hB a v theta jordanAxes 0 hCov hAxes hvk hka hva wf wg hf hg hV hm hU hA hframe hl hR2
  obtain ⟨w,hw,hdet⟩:=c.fixed_I5_rank_one_eval_ruling heta G hG hB a s ha hs h3 hsub e f hef heJ hfJ heG hfG hcover hind
    jordanAxes 0 hAxes hCov wf wg hf hg hIgen hVnz hframe hq hL
  exact c.jordan_q6_nonzero_word_has_binary_regular_probe heta he G hB hmask hzero wg hg hframe hl w hw hdet

#print axioms RegularResponseRows.semi_fixed_I5_R2_q6_impossible
#print axioms RegularResponseRows.jordan_fixed_I5_R2_q6_impossible
end M3Atoms
