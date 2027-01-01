import RegularStationRulingAssembly
import RegularSpecialMomentAlgebra
import RegularSemiBinaryTerminal
import RegularJordanQ5L4Terminal
import RegularLiteralD8Assembly
import RegularFixedMaskOnPlane
/-! Native rank-four q5 endpoint, both regular gauges. The semisimple
branch retains the exact fixed literal-law genericity hypothesis until
it is discharged by the original-source finite polynomial open. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def FixedI4LawOnChart (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I) (k:Fin 3→K):Prop:=
  ∀ (J:Finset I) (v r:Fin 3→K),(∀ i∉G,Matrix.vecMul k (T.U i)=0) → r ≠ 0 → v ≠ 0 →
    (activeSlice T.rotate (Matrix.vecMulVec v r)).card=3→
    PairQuotientGeneric eta (retainedRowProbe T (G\J) k) (retainedRowProbe T (G\J) r) (retainedRowProbe T (G\J) k v)

theorem commonZeroLabels_eval_ray
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u v k:Fin 3→K) (hu:u≠0) (hv:v∉K∙u)
    (G:Finset I) (hm:∀ i∈G,T.maskLin eta k i≠0) (hcap:EvalPointCapacity T eta):
    (commonZeroLabels T eta G u v).card≤3:=by
  classical
  obtain ⟨a,ha,hA⟩:=two_annihilator_ray u v hu hv
  apply hcap a ha
  intro i hi
  exact hA ((T.U i).mulVec eta) (by rw [←T.maskLin_dot];exact (Finset.mem_filter.mp hi).2.1)
    (by rw [←T.maskLin_dot];exact (Finset.mem_filter.mp hi).2.2)

theorem RegularResponseRows.semi_q5_L4_terminal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4) (hi:Fintype.card I=21)
    (G:Finset I) (hG:(Gᶜ).card=4) (hB:Function.Injective (partialBetaLin T G)) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (ha2:a 2=0)
    (hcompat:PartialCompatModulo h eta G hB a)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3) (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hcap:EvalPointCapacity T eta) (hPlane:EvalPlaneCapacity T eta)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H≤2) (hbank:∀ i∉G,T.U i∈columnBank H)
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
    (hLaw:FixedI4LawOnChart T eta G (unitVec 2)):False:=by
  classical
  let k:=unitVec (K:=K) 2
  let wg:=restrictedSecondWord T eta G z
  have hk:k≠0:=unitVec_nonzero 2
  have hg:=c.semi_original_special_point G hB
  obtain ⟨rExtra,hrEta,hrow⟩:=fixed_I4_quotient_row h eta a s ha hs G hG h3 hsub hcap H hH hbank
  let theta:=extraMomentDirection eta c.theta1 rExtra
  have ⟨htR,htF,htG⟩:=c.extraMomentDirection_data rExtra hrEta
  have hInj(w:partialSecondConductor T eta G)(hw:w≠0):Function.Injective (PartialRepInU T eta G hB w):=
    partialRep_word_input_injective T eta k G hB w hw hnz hm (hzero w)
  obtain ⟨R,hu2,hv2⟩:=c.semi_common_row_relation heta he G hB a ha2 hcompat wf hf hInj hq
  obtain ⟨L,hL⟩:=exact_extra_moment_linear h eta a k rExtra theta c.f G hB wf wg R hframe htR htF hrow hker hm hM
  have hA (p:(dotLin a).ker)(i:I)(hi:i∉G):T.alpha (Matrix.vecMulVec theta p.val) i=0:=
    outer_alpha_zero_of_quotient_row T theta p.val rExtra i htR (hrow p.val (by rw [dotProduct_comm];exact p.property) i hi)
  have ht:(PartialRep T eta G hB k wg).val.mulVec theta=k:=by rw [hg,Matrix.vecMulVec_mulVec,htG,op_smul_eq_smul,one_smul]
  obtain ⟨hJnon,hplane⟩:=q5_common_zero_nonempty_and_bank h eta a k theta c.f ha hk G hB wf wg R L hL hm hzero hA k ht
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
  have hkO:∀ i∉G,Matrix.vecMul k (T.U i)=0:=by
    intro i hi'
    exact fixedMask_literal_on_plane T eta k hk Gᶜ (by rw [hG]) H hH (fun j hj=>hbank j (Finset.mem_compl.mp hj))
      (fun j hj=>hm0 j (Finset.mem_compl.mp hj)) hne hcap i (Finset.mem_compl.mpr hi')
  have hf0:c.f≠0:=by
    intro hz
    have hh:=c.hf0
    rw [hz,zero_dotProduct] at hh
    exact zero_ne_one hh
  have hka:dotProduct k a=0:=by simp [k,unitVec,dotProduct_single_one,ha2]
  exact special_J_selected_moment_terminal h hi eta a s k c.f c.g rExtra theta ha hs hk hf0 c.hfeta c.hgeta hrEta htF htG htR
    G (activeSlice T (Matrix.vecMulVec a s)) hG17 h3 hsub rfl e heG he0 hcover hB wf wg R L hL hm hrow hka hkO hPlane hdir hne J rfl hJ3
    v r hv hr hra hS3 hS hSe (hLaw J v r hkO hr hv hS3)

#print axioms RegularResponseRows.semi_q5_L4_terminal
end M3Atoms
