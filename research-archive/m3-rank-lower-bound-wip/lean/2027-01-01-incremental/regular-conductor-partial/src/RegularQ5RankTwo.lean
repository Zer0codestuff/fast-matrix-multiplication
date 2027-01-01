import RegularQ5CommonLeftConnector
/-! Complete fixed I4 q5 projected rank≤2 branch, including arbitrary
inactive labels: either a non-collinear active left pair or the native
common-left obstruction. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I : Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.q5_I4_projected_rank_le_two_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I) (hG:(Gᶜ).card=4)
    (hB:Function.Injective (partialBetaLin T G)) (a s kMask k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB kMask wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB kMask wg).val=Matrix.vecMulVec k c.g)
    (hzero:∀ (w : partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB kMask w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hgen:FixedResponderMomentGeneric T eta a k) (hm:∀ i∈G,T.maskLin eta kMask i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (hL:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))≤2) : False := by
  classical
  by_cases hex:∃ j:G,partialWordVector T eta G wf wg j≠0∧(T.W j.val).mulVec a≠0
  · obtain ⟨j0,hb0,hj0⟩:=hex
    by_cases hpair:∃ j1:G,partialWordVector T eta G wf wg j1≠0∧(T.W j1.val).mulVec a∉K∙(T.W j0.val).mulVec a
    · obtain ⟨j1,hb1,hj1⟩:=hpair
      exact c.projected_rank_two_active_pair_impossible heta G hB a kMask k ha hk wf wg hf hg hzero hV hgen hm j0 j1 hj0 hj1 hb0 hb1 hL
    · push Not at hpair
      exact c.q5_I4_projected_common_left_impossible heta G hG hB a s kMask k ((T.W j0.val).mulVec a) ha hs hk hj0 h3 hsub hcap wf wg hf hg hV hgen hframe hq hpair
  · push Not at hex
    apply c.q5_I4_projected_common_left_impossible heta G hG hB a s kMask k (unitVec 0) ha hs hk (unitVec_nonzero 0) h3 hsub hcap wf wg hf hg hV hgen hframe hq
    intro i hi
    rw [hex i hi]
    exact Submodule.zero_mem _

#print axioms RegularResponseRows.q5_I4_projected_rank_le_two_impossible
end M3Atoms
