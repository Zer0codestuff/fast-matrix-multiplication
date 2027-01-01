import RegularI5OmittedSkewLine
import RegularI5StationRowProjection
import RegularCommonZeroLinear
/-! Full compatibility modulo the actual station follows if all
literal first-weighted skew defects outside the station vanish
except at one extra. This uses the fixed extra row only after
the native product has been shown to annihilate eta. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem omitted_ann_row_proportional
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)(a k p u:Fin 3→K)
    (ha:a≠0)(hk:k≠0)(hp:p∉K∙k)(hka:dotProduct k a=0)(hpa:dotProduct p a=0)
    (hu:dotProduct u a=0)(i:I)(hU:Matrix.vecMul k (T.U i)=0):
    Matrix.vecMul u (T.U i)∈K∙Matrix.vecMul p (T.U i):=by
  have he:=pair_span_eq_ann k p a hk hp ha hka hpa
  have hM:u∈(K∙k)⊔(K∙p):=by
    rw [he]
    apply LinearMap.mem_ker.mpr
    change dotProduct a u=0
    rwa [dotProduct_comm]
  obtain ⟨x,hx,y,hy,hu'⟩:=Submodule.mem_sup.mp hM
  obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hx
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hy
  refine Submodule.mem_span_singleton.mpr ⟨t,?_⟩
  rw [←hu',←hs,←ht,Matrix.add_vecMul,Matrix.smul_vecMul,Matrix.smul_vecMul,hU,smul_zero,zero_add]

theorem partialCompatModulo_of_one_weighted_extra
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}(h:T.BrentExact)(eta a k p:Fin 3→K)
    (ha:a≠0)(hk:k≠0)(hp:p∉K∙k)(hka:dotProduct k a=0)(hpa:dotProduct p a=0)
    (G J:Finset I)(hB:Function.Injective (partialBetaLin T G))(e:I)
    (hU:Matrix.vecMul k (T.U e)=0)(hEval:dotProduct (Matrix.vecMul p (T.U e)) eta≠0)
    (hStation:∀ i∈J,T.U i∈pointBank a)
    (hDefect:∀ (d:T.conductorD eta)(w:partialSecondConductor T eta G)(u v:Fin 3→K)(i:I),
      i∉G→i∉J→i≠e→d.val i*partialSkewWord T eta G hB w u v i=0):
    PartialCompatModulo h eta G hB a:=by
  classical
  intro d w u v r hr
  let L:=K∙Matrix.vecMul p (T.U e)
  let A:=h.firstRepLin eta d u*(PartialRep T eta G hB v w).val
  let B:=h.firstRepLin eta d v*(PartialRep T eta G hB u w).val
  have heq:Matrix.vecMul r A-Matrix.vecMul r B∈L:=by
    change Matrix.vecMul r (h.firstRepLin eta d u*(PartialRep T eta G hB v w).val)-
      Matrix.vecMul r (h.firstRepLin eta d v*(PartialRep T eta G hB u w).val)∈_
    rw [←h.mul_cycleCB,←h.mul_cycleCB,Matrix.vecMul_sum,Matrix.vecMul_sum,←Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i hi
    rw [Matrix.vecMul_smul,Matrix.vecMul_smul,←sub_smul]
    have hc:(T.beta (PartialRep T eta G hB v w).val i*T.gamma (h.firstRepLin eta d u) i)-
      T.beta (PartialRep T eta G hB u w).val i*T.gamma (h.firstRepLin eta d v) i=
        d.val i*partialSkewWord T eta G hB w u v i:=by
      rw [h.gamma_firstRepLin,h.gamma_firstRepLin]
      change _=d.val i*(T.maskLin eta u i*T.beta (PartialRep T eta G hB v w).val i-
        T.maskLin eta v i*T.beta (PartialRep T eta G hB u w).val i)
      ring
    rw [hc]
    by_cases hI:i∈G
    · rw [partialSkewWord_zero_on_G T eta G hB w u v i hI,mul_zero,zero_smul]
      exact Submodule.zero_mem _
    by_cases hJ:i∈J
    · have hrow:Matrix.vecMul r (T.U i)=0:=by
        funext q
        obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hStation i hJ q)
        change dotProduct r (fun j=>T.U i j q)=0
        rw [←ht,dotProduct_smul,hr,smul_zero]
      rw [hrow,smul_zero]
      exact Submodule.zero_mem _
    by_cases hE:i=e
    · subst i
      exact Submodule.smul_mem L _ (omitted_ann_row_proportional T a k p r ha hk hp hka hpa hr e hU)
    · rw [hDefect d w u v i hI hJ hE,zero_smul]
      exact Submodule.zero_mem _
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp heq
  have hA:A.mulVec eta=0:=by
    change (h.firstRepLin eta d u*(PartialRep T eta G hB v w).val).mulVec eta=0
    rw [←Matrix.mulVec_mulVec,partialRep_input_zero,Matrix.mulVec_zero]
  have hB0:B.mulVec eta=0:=by
    change (h.firstRepLin eta d v*(PartialRep T eta G hB u w).val).mulVec eta=0
    rw [←Matrix.mulVec_mulVec,partialRep_input_zero,Matrix.mulVec_zero]
  have hh:=congrArg (fun x:Fin 3→K=>dotProduct x eta) ht
  have hdotA:dotProduct (Matrix.vecMul r A) eta=0:=by rw [←Matrix.dotProduct_mulVec,hA,dotProduct_zero]
  have hdotB:dotProduct (Matrix.vecMul r B) eta=0:=by rw [←Matrix.dotProduct_mulVec,hB0,dotProduct_zero]
  rw [smul_dotProduct,sub_dotProduct,hdotA,hdotB,sub_self,smul_eq_mul] at hh
  have ht0:t=0:=(mul_eq_zero.mp hh).resolve_right hEval
  rw [ht0,zero_smul] at ht
  exact sub_eq_zero.mp ht.symm

theorem fixed_I5_extra_inactive_compat
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}(h:T.BrentExact)(eta u0 a s k p:Fin 3→K)
    (ha:a≠0)(hs:s≠0)(hk:k≠0)(hp:p∉K∙k)(hka:dotProduct k a=0)(hpa:dotProduct p a=0)
    (G:Finset I)(hG:Gᶜ.card=5)(hW:Module.finrank K (labelSpan (K:=K) T.W Gᶜ)=4)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hB:Function.Injective (partialBetaLin T G))(w:partialSecondConductor T eta G)
    (z:T.secondZ eta)(hz:z.val≠0)(ht:Module.finrank K (T.secondZ eta)=1)
    (hn:∀ i,T.maskLin eta u0 i=1)(hNot:w∉K∙restrictedSecondWord T eta G z)
    (i j:I)(hcover:∀ l∉G,l≠i→l≠j→l∈activeSlice T (Matrix.vecMulVec a s))
    (hInactive:∀ u:Fin 3→K,T.beta (PartialRep T eta G hB u w).val i=0)
    (hU:Matrix.vecMul k (T.U j)=0)(hEval:(T.U j).mulVec eta∉K∙a):
    PartialCompatModulo h eta G hB a:=by
  obtain ⟨b,c,hRec,hRecip⟩:=rankOne_support3_reciprocal h a s ha hs (by simp) h3
  have hStation(l:I)(hl:l∈activeSlice T (Matrix.vecMulVec a s)):T.U l∈pointBank a:=by
    rw [(hRec ⟨l,hl⟩).1]
    intro q
    exact Submodule.mem_span_singleton.mpr ⟨b ⟨l,hl⟩ q,by funext p;simp [Matrix.col,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm]⟩
  have hSkew:=omitted_inactive_label_all_skew_zero h eta u0 G hG hW hB w z hz ht hn hNot i hInactive
  apply partialCompatModulo_of_one_weighted_extra h eta a k p ha hk hp hka hpa G _ hB j hU
    (station_extra_row_eta_nonzero T eta a k p ha hk hp hka hpa j hU hEval) hStation
  intro d w' u v l hL hJ hne
  have he:l=i:=by
    by_contra hn
    exact hJ (hcover l hL hn hne)
  rw [he,hSkew,mul_zero]

#print axioms omitted_ann_row_proportional
#print axioms partialCompatModulo_of_one_weighted_extra
#print axioms fixed_I5_extra_inactive_compat
end M3Atoms
