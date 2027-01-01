import RegularQ5ExtraMoment
/-! Cancel the common-row relation away from the common-zero labels.
The final native contraction may use any input probe t, since the
omitted alpha coefficients vanish. In Jordan use e1 rather than
its distinguished e0; this is essential for a nonzero response. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

noncomputable def commonZeroLabels (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (G:Finset I) (u v:Fin 3→K):Finset I:=by
  classical
  exact G.filter (fun i=>T.maskLin eta u i=0∧T.maskLin eta v i=0)

theorem common_row_word_relation_at
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (other original:partialSecondConductor T eta G) (f:Fin 3→K) (R:RegularCommonRowRelation T eta G hB other original f)
    (i:G) : T.maskLin eta R.u i.val*other.val i=T.maskLin eta R.v i.val*original.val i:=by
  have hh:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>T.beta M i.val) R.hRel
  simpa only [partialRep_beta] using hh

theorem cancel_common_row_moment_off_zero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta k theta a:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (other original:partialSecondConductor T eta G)
    (f:Fin 3→K) (R:RegularCommonRowRelation T eta G hB other original f)
    (L:(dotLin a).ker→ₗ[K](Fin 3→K))
    (hL:∀ v:(dotLin a).ker,∀ i:G,T.maskLin eta R.u i.val*T.alpha (Matrix.vecMulVec theta v.val) i.val=
        T.maskLin eta k i.val*T.maskLin eta (L v) i.val)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (v:(dotLin a).ker) (l m:K) (hv:L v=l•R.u+m•R.v)
    (i:G) (hi:i.val∉commonZeroLabels T eta G R.u R.v) :
    T.alpha (Matrix.vecMulVec theta v.val) i.val*original.val i=
      T.maskLin eta k i.val*(l*original.val i+m*other.val i):=by
  classical
  have hrel:=common_row_word_relation_at T eta G hB other original f R i
  have hh:=hL v i
  rw [hv,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hh
  by_cases h0:T.maskLin eta R.u i.val=0
  · have h1:T.maskLin eta R.v i.val≠0:=by
      intro hz;exact hi (Finset.mem_filter.mpr ⟨i.property,h0,hz⟩)
    rw [h0,zero_mul] at hrel
    have horig:original.val i=0:=(mul_eq_zero.mp hrel.symm).resolve_left h1
    have hm0:m=0:=by
      rw [h0,mul_zero,zero_add,zero_mul] at hh
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (hm i.val i.property))).resolve_right h1
    rw [horig,hm0,mul_zero,mul_zero,zero_mul,zero_add,mul_zero]
  · apply mul_left_cancel₀ h0
    calc
      T.maskLin eta R.u i.val*(T.alpha (Matrix.vecMulVec theta v.val) i.val*original.val i)=
          T.maskLin eta k i.val*(l*(T.maskLin eta R.u i.val*original.val i)+m*(T.maskLin eta R.v i.val*original.val i)):=by
        rw [←mul_assoc,hh];ring
      _ = T.maskLin eta R.u i.val*(T.maskLin eta k i.val*(l*original.val i+m*other.val i)):=by rw [←hrel];ring

theorem common_row_zero_label_native_bank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k theta f:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (other original:partialSecondConductor T eta G) (R:RegularCommonRowRelation T eta G hB other original f)
    (L:(dotLin a).ker→ₗ[K](Fin 3→K))
    (hL:∀ v:(dotLin a).ker,∀ i:G,T.maskLin eta R.u i.val*T.alpha (Matrix.vecMulVec theta v.val) i.val=
        T.maskLin eta k i.val*T.maskLin eta (L v) i.val)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0)
    (hA:∀ v:(dotLin a).ker,∀ i∉G,T.alpha (Matrix.vecMulVec theta v.val) i=0)
    (v:(dotLin a).ker) (l m:K) (hv:L v=l•R.u+m•R.v)
    (t:Fin 3→K) :
    Matrix.vecMulVec ((PartialRep T eta G hB t original).val.mulVec theta) v.val∈
      labelSpan (K:=K) T.W (commonZeroLabels T eta G R.u R.v):=by
  classical
  let J:=commonZeroLabels T eta G R.u R.v
  let A:=Matrix.vecMulVec theta v.val
  let mix:=l•original+m•other
  have hOld:=LinearMap.mem_ker.mp (partial_mask_moment_kernel h eta k G hB hzero t)
  have hMoment:=LinearMap.congr_fun hOld mix
  change (∑ i:G,(T.maskLin eta t i.val*T.maskLin eta k i.val*mix.val i)•T.W i.val)=0 at hMoment
  have hNative:=partial_native_outer h eta G hB t v.val theta original (fun i hi=>by rw [hA v i hi,zero_mul])
  rw [partialSecondResponse_apply] at hNative
  rw [←hNative,←sub_zero (∑ i:G,(T.alpha A i.val*T.maskLin eta t i.val*original.val i)•T.W i.val),←hMoment,←Finset.sum_sub_distrib]
  let coeff:G→K:=fun i=>T.alpha A i.val*T.maskLin eta t i.val*original.val i-T.maskLin eta t i.val*T.maskLin eta k i.val*mix.val i
  have hcoeff(i:G)(hi:i.val∉J):coeff i=0:=by
    have hh:=cancel_common_row_moment_off_zero T eta k theta a G hB other original f R L hL hm v l m hv i hi
    change T.alpha A i.val*T.maskLin eta t i.val*original.val i-T.maskLin eta t i.val*T.maskLin eta k i.val*(l*original.val i+m*other.val i)=0
    rw [show T.alpha A i.val*T.maskLin eta t i.val*original.val i=T.maskLin eta t i.val*(T.alpha A i.val*original.val i) by ring,hh]
    ring
  simp_rw [←sub_smul]
  apply Submodule.sum_mem
  intro i hi
  by_cases hiJ:i.val∈J
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val,hiJ⟩,rfl⟩)
  · change coeff i•T.W i.val∈_
    rw [hcoeff i hiJ,zero_smul]
    exact Submodule.zero_mem _

#print axioms cancel_common_row_moment_off_zero
#print axioms common_row_zero_label_native_bank
end M3Atoms
