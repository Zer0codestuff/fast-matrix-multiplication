import RegularQ5L4Terminal
import RegularMovingSpecialMoment
/-! Full semisimple I4 rank-four q5 endpoint with fixed complementary
row probes selected before eta, rather than a fixed omitted plane. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]
theorem RegularResponseRows.semi_general_q5_L4_terminal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4) (hi:Fintype.card I=21)
    (G:Finset I) (hG:(Gᶜ).card=4) (hB:Function.Injective (partialBetaLin T G)) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (ha2:a 2=0)
    (hcompat:PartialCompatModulo h eta G hB a)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3) (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hcap:EvalPointCapacity T eta) (hPlane:EvalPlaneCapacity T eta)
    (wf:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hzero:∀ (w:partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB (unitVec 2) w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec 2)=0)
    (hm:∀ i∈G,T.maskLin eta (unitVec 2) i≠0)
    (hm0:∀ i∉G,T.maskLin eta (unitVec 2) i=0)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,(∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta) (hne:∀ i,(T.U i).mulVec eta≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•restrictedSecondWord T eta G z)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (hspan:Module.finrank K (partialSecondSpanMap T eta G).range=14)
    (hker:(partialSecondSpanMap T eta G).ker=(retainedMomentMap T eta (unitVec 2) G).range)
    (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hLaw:MovingI4LawOnChart T eta a s):False:=by
  classical
  let k:=unitVec (K:=K) 2
  let wg:=restrictedSecondWord T eta G z
  have hk:k≠0:=unitVec_nonzero 2
  have hg:=c.semi_original_special_point G hB
  have hInj(w:partialSecondConductor T eta G)(hw:w≠0):Function.Injective (PartialRepInU T eta G hB w):=
    partialRep_word_input_injective T eta k G hB w hw hnz hm (hzero w)
  obtain ⟨R,hu2,hv2⟩:=c.semi_common_row_relation heta he G hB a ha2 hcompat wf hf hInj hq
  obtain ⟨hJnon,hplane⟩:=c.general_I4_common_zero a s k k ha hs hk
    G hG h3 hsub hcap hB wf wg R hframe
    (fun theta hfθ hgθ=>by rw [hg,Matrix.vecMulVec_mulVec,hgθ,op_smul_eq_smul,one_smul])
    hker hm hzero hM
  let J:=commonZeroLabels T eta G R.u R.v
  have hJG:J⊆G:=Finset.filter_subset _ _
  have hJle:J.card≤3:=commonZeroLabels_eval_ray T eta R.u R.v k R.hu R.hv G hm hcap
  have hG17:G.card=17:=by have hh:=Finset.card_compl G;rw [hG,hi] at hh;omega
  have hAlpha:=I4_retained_alpha_injective h hi.le a s ha hs G hG h3 hsub
  obtain ⟨hDim,hDker,hDinj⟩:=c.literal_D8_exact_kernel G hG17 hB semiAxes 2
    (by intro j;fin_cases j <;> decide) (by intro p;fin_cases p;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩;exact Or.inl rfl) wf wg hf hg hm hframe hV hAlpha hspan
  have haxes:∀ j,k (semiAxes j)=0:=by intro j;fin_cases j <;> simp [semiAxes,k,unitVec]
  have hNozero:=q5_literal_D_no_zero_on_J h G J hG hJG hJle a s k ha hs hk h3 hsub semiAxes haxes hV hDker hplane
  obtain ⟨hJ3,hW,hLine,hPure,hNZero⟩:=q5_literal_J_geometry T G J hJG hJle hJnon a k ha hk semiAxes haxes hplane hNozero
  obtain ⟨A,hA0,hAS⟩:=c.J_literal_alpha_relation G J hJG hJ3 semiAxes k hDker hDinj hLine
  have hAa:=literal_supported_relation_ann_station h G J hJG a k hk semiAxes haxes hV hPure A hAS
  obtain ⟨e,he0,heG,hcover,hExtra⟩:=I4_unique_extra_outside_station h eta a s ha hs G hG h3 hsub hcap
  obtain ⟨v,r,hv,hr,hra,hEq,hS3,hS,hSe⟩:=q5_select_actual_opposite_atom h hi.le G J hJG hJ3 a s k ha hs hk e he0 heG hcover h3 hplane A hA0 hAa hAS
  rw [hEq] at hS3 hS hSe
  have hka:dotProduct k a=0:=by simp [k,unitVec,dotProduct_single_one,ha2]
  have hke:dotProduct k ((T.U e).mulVec eta)=0:=by rw [←T.maskLin_dot];exact hm0 e heG
  exact moving_J_selected_moment_terminal h hi eta a s k c.f ha hs hk
    G (activeSlice T (Matrix.vecMulVec a s)) hG17 h3 hsub rfl e heG he0 hcover hB wf wg R
    hframe hker hM hm hka hke hPlane hdir hne J rfl hJ3 v r hv hr hra hS3 hS hSe hLaw

#print axioms RegularResponseRows.semi_general_q5_L4_terminal
end M3Atoms
