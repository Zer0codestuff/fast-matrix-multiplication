import RegularI5ProjectedBank
import RegularLiteralD8Assembly
/-! Exact literal D7 kernel and projection injection when the
sixteen retained labels have selected span thirteen. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
section Abstract
variable {K I X Y:Type*} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
theorem exact_literal_bank_seven_kernel_of_projection
    {G:Finset I} (A:Matrix (Fin 3) (Fin 3) K→ₗ[K](G→K)) (hA:Function.Injective A)
    (D:(G→K)→ₗ[K]X) (P:X→ₗ[K]Y)
    (hG:G.card=16) (hAD:A.range≤D.ker) (hproj:7≤Module.finrank K (D.range.map P)) :
    Module.finrank K D.range =7∧D.ker=A.range∧Function.Injective (P.domRestrict D.range) :=by
  have hAd:Module.finrank K A.range=9:=by rw [LinearMap.finrank_range_of_inj hA,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self]
  have hdl:=Submodule.finrank_mono hAD
  have hdim:=D.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hG] at hdim
  have hmap:=Submodule.finrank_map_le P D.range
  have hd:Module.finrank K D.range =7:=by omega
  have hker:D.ker=A.range:= (Submodule.eq_of_le_of_finrank_le hAD (by omega)).symm
  let P':D.range→ₗ[K]Y:=P.domRestrict D.range
  have hP':Module.finrank K P'.range =7:=by
    rw [LinearMap.range_domRestrict]
    omega
  have hp:=P'.finrank_range_add_finrank_ker
  rw [hP',hd] at hp
  refine ⟨hd,hker,?_⟩
  change Function.Injective P'
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

end Abstract
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]
theorem RegularResponseRows.literal_D7_exact_kernel
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (axes:Fin 2→Fin 3) (j:Fin 3) (haxes:∀ i,axes i≠j) (hcover:∀ p:Fin 3,p=j∨∃ i,axes i=p)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec j) wf).val=Matrix.vecMulVec (unitVec j) c.f)
    (hg:(PartialRep T eta G hB (unitVec j) wg).val=Matrix.vecMulVec (unitVec j) c.g)
    (hm:∀ i∈G,T.maskLin eta (unitVec j) i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec j)=0)
    (hAlpha:Function.Injective (retainedAlphaLin T G))
    (hspan:Module.finrank K (partialSecondSpanMap T eta G).range=13) :
    let D:=literalDMap T G axes (unitVec j)
    let P:=literalRightProbeMap c.f c.g
    Module.finrank K D.range=7∧D.ker=(retainedAlphaLin T G).range∧Function.Injective (P.domRestrict D.range) :=by
  let D:=literalDMap T G axes (unitVec j)
  let P:=literalRightProbeMap c.f c.g
  have hdim:=response_drop_frame_rank_budget (partialSecondSpanMap T eta G).range axes j wf wg hcover hframe
  rw [hspan,←c.literal_right_projection_bank G hB axes (unitVec j) wf wg hf hg hm] at hdim
  exact exact_literal_bank_seven_kernel_of_projection (retainedAlphaLin T G) hAlpha D P hG
    (retained_alpha_literalD_kernel h G axes (unitVec j) (fun i=>by simp [unitVec,Pi.single_apply,haxes i]) hV) (by change 7≤Module.finrank K ((literalDMap T G axes (unitVec j)).range.map (literalRightProbeMap c.f c.g));omega)

#print axioms RegularResponseRows.literal_D7_exact_kernel
end M3Atoms
