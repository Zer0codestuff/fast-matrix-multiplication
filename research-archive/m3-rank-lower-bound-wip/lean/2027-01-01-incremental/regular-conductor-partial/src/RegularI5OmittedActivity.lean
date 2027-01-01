import RegularI5ThinPropagation
import RegularPartialExtension
import RegularI5BinaryChartProbe
/-! The common-image singular response has every old station beta
coordinate active somewhere; another omitted coordinate must be
active because otherwise its skew defect is supported on the
independent old three-label W bank and it would extend to t=1. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem common_image_station_all_beta_active
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a s k b:Fin 3→K) (heta:eta≠0) (ha:a≠0) (hs:s≠0) (hb:b≠0) (hbk:b∉K∙k)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (d:(activeSlice T (Matrix.vecMulVec a s))→Fin 3→K)
    (hV:∀ j:(activeSlice T (Matrix.vecMulVec a s)),T.V j.val=Matrix.vecMulVec (d j) s)
    (hD:∀ j,d j∉K∙eta) (hsk:dotProduct s k=0)
    (hFull:∀ r:Fin 3→K,dotProduct r eta=0→∃ u:Fin 3→K,u 2=0∧(PartialRep T eta G hB u w).val=Matrix.vecMulVec b r)
    (hLift:∀ j:(activeSlice T (Matrix.vecMulVec a s)),b∈(K∙(T.W j.val).mulVec a)⊔(K∙k)):
    ∀ j:(activeSlice T (Matrix.vecMulVec a s)),∃ u:Fin 3→K,T.beta (PartialRep T eta G hB u w).val j.val≠0:=by
  classical
  have hsb:dotProduct s b≠0:=by
    obtain ⟨j,hj⟩: (activeSlice T (Matrix.vecMulVec a s)).Nonempty:=Finset.card_pos.mp (by omega)
    let j':(activeSlice T (Matrix.vecMulVec a s)):=⟨j,hj⟩
    obtain ⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp (hLift j')
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hx
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hy
    intro hz
    have hh:=congrArg (dotProduct s) he
    rw [←hc,←ht,dotProduct_add,dotProduct_smul,dotProduct_smul,hsk,smul_zero,add_zero,hz,smul_eq_mul] at hh
    have hγ:dotProduct s ((T.W j).mulVec a)≠0:=by
      have hh: T.gamma (Matrix.vecMulVec a s) j≠0:=(Finset.mem_filter.mp hj).2
      rwa [gamma_outer_wRow,wRow,←Matrix.dotProduct_mulVec] at hh
    have hc0:c=0:=(mul_eq_zero.mp hh).resolve_right hγ
    apply hbk
    rw [←he,←hc,←ht,hc0,zero_smul,zero_add]
    exact (K∙k).smul_mem _ (Submodule.mem_span_singleton_self _)
  intro j
  obtain ⟨r0,r,hr00,hr01,hr0,hr1⟩:=dual_probes_of_nonprop eta (d j) heta (hD j)
  obtain ⟨u,hu,hEq⟩:=hFull r hr0
  refine ⟨u,?_⟩
  rw [hEq]
  change Matrix.trace (Matrix.vecMulVec b r*T.V j.val)≠0
  rw [hV j]
  rw [Matrix.vecMulVec_mul_vecMulVec,hr1,one_smul,Matrix.trace_vecMulVec]
  rwa [dotProduct_comm]

theorem zero_skew_of_station_only_beta
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta:Fin 3→K) (G J:Finset I) (hJG:J⊆Gᶜ)
    (hJ:Module.finrank K (labelSpan (K:=K) T.W J)=J.card)
    (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (hBeta:∀ i∉G, i∉J→∀ u:Fin 3→K,T.beta (PartialRep T eta G hB u w).val i=0):
    ∀ u v i,partialSkewWord T eta G hB w u v i=0:=by
  classical
  let L:=bankMap (K:=K) (fun j:J=>T.W j.val)
  have hL:Function.Injective L:=by
    have hh:=L.finrank_range_add_finrank_ker
    rw [bankMap_range,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hh
    change Module.finrank K (labelSpan (K:=K) T.W J)+Module.finrank K L.ker=J.card at hh
    rw [hJ] at hh
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  intro u v
  let e:=partialSkewWord T eta G hB w u v
  have hSup(i:I)(hi:i∉J):e i=0:=by
    by_cases hI:i∈G
    · exact partialSkewWord_zero_on_G T eta G hB w u v i hI
    · change T.maskLin eta u i*T.beta (PartialRep T eta G hB v w).val i-
        T.maskLin eta v i*T.beta (PartialRep T eta G hB u w).val i=0
      rw [hBeta i hI hi v,hBeta i hI hi u,mul_zero,mul_zero,sub_zero]
  have hNative:=partialSkewWord_literal_W_relation h eta G hB w u v
  have hsum:L (fun j:J=>e j.val)=0:=by
    change (∑ j:J,e j.val•T.W j.val)=0
    rw [←Finset.sum_subtype J (fun _=>Iff.rfl) (fun j:I=>e j•T.W j),Finset.sum_subset (Finset.subset_univ J) (fun j _ hj=>by rw [hSup j hj,zero_smul])]
    exact hNative
  have hz:=hL (hsum.trans L.map_zero.symm)
  intro i
  by_cases hi:i∈J
  · exact congrFun hz ⟨i,hi⟩
  · exact hSup i hi

theorem RegularResponseRows.semi_singular_word_not_original
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (w:partialSecondConductor T eta G) (hw:w≠0)
    (hdet:∀ theta,(binaryResponseAt T eta G hB w semiAxes theta).det=0):
    w∉K∙restrictedSecondWord T eta G z:=by
  intro hm
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hm
  have ht0:t≠0:=fun he=>hw (by rw [←ht,he,zero_smul])
  have h1:binaryResponseAt T eta G hB w semiAxes c.theta0=t•(1:Matrix (Fin 2) (Fin 2) K):=by
    rw [←ht,←add_zero (t•restrictedSecondWord T eta G z)]
    have he:=binaryResponseAt_word_linear T eta G hB semiAxes (restrictedSecondWord T eta G z) w c.theta0 t 0
    rw [zero_smul,add_zero,zero_smul,add_zero,(c.semi_true_binary_values G hB).1] at he
    simpa using he
  have hh:=hdet c.theta0
  rw [h1,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one] at hh
  exact (pow_ne_zero _ ht0) hh

#print axioms common_image_station_all_beta_active
#print axioms zero_skew_of_station_only_beta
#print axioms RegularResponseRows.semi_singular_word_not_original
end M3Atoms
