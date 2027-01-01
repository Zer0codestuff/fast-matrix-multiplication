import RegularLiteralDProjection
/-! Native D8 saturation on the exact retained span rank fourteen. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.literal_D8_exact_kernel
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (G:Finset I) (hG:G.card=17) (hB:Function.Injective (partialBetaLin T G))
    (axes:Fin 2→Fin 3) (j:Fin 3) (haxes:∀ i,axes i≠j) (hcover:∀ p:Fin 3,p=j∨∃ i,axes i=p)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec j) wf).val=Matrix.vecMulVec (unitVec j) c.f)
    (hg:(PartialRep T eta G hB (unitVec j) wg).val=Matrix.vecMulVec (unitVec j) c.g)
    (hm:∀ i∈G,T.maskLin eta (unitVec j) i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec j)=0)
    (hAlpha:Function.Injective (retainedAlphaLin T G))
    (hspan:Module.finrank K (partialSecondSpanMap T eta G).range=14) :
    let D:=literalDMap T G axes (unitVec j)
    let P:=literalRightProbeMap c.f c.g
    Module.finrank K D.range=8∧D.ker=(retainedAlphaLin T G).range∧Function.Injective (P.domRestrict D.range) :=by
  let D:=literalDMap T G axes (unitVec j)
  let P:=literalRightProbeMap c.f c.g
  have hdim:=response_drop_frame_rank_budget (partialSecondSpanMap T eta G).range axes j wf wg hcover hframe
  rw [hspan,←c.literal_right_projection_bank G hB axes (unitVec j) wf wg hf hg hm] at hdim
  exact exact_literal_bank_kernel_of_projection (retainedAlphaLin T G) hAlpha D P hG
    (retained_alpha_literalD_kernel h G axes (unitVec j) (fun i=>by simp [unitVec,Pi.single_apply,haxes i]) hV) (by change 8≤Module.finrank K ((literalDMap T G axes (unitVec j)).range.map (literalRightProbeMap c.f c.g));omega)

#print axioms RegularResponseRows.literal_D8_exact_kernel
end M3Atoms
