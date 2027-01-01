import RegularQ5MomentCancellation
import RegularGeneralMomentTest
import RegularCommonZeroLinear
/-! Arbitrary linear physical test family with omitted alpha zero. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem cancel_common_row_matrix_moment_off_zero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta k a:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (other original:partialSecondConductor T eta G)
    (f:Fin 3→K) (R:RegularCommonRowRelation T eta G hB other original f)
    (A:(dotLin a).ker→ₗ[K]Matrix (Fin 3) (Fin 3) K)
    (L:(dotLin a).ker→ₗ[K](Fin 3→K))
    (hL:∀ v:(dotLin a).ker,∀ i:G,T.maskLin eta R.u i.val*T.alpha (A v) i.val=
        T.maskLin eta k i.val*T.maskLin eta (L v) i.val)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (v:(dotLin a).ker) (l m:K) (hv:L v=l•R.u+m•R.v)
    (i:G) (hi:i.val∉commonZeroLabels T eta G R.u R.v) :
    T.alpha (A v) i.val*original.val i=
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
      T.maskLin eta R.u i.val*(T.alpha (A v) i.val*original.val i)=
          T.maskLin eta k i.val*(l*(T.maskLin eta R.u i.val*original.val i)+m*(T.maskLin eta R.v i.val*original.val i)):=by
        rw [←mul_assoc,hh];ring
      _ = T.maskLin eta R.u i.val*(T.maskLin eta k i.val*(l*original.val i+m*other.val i)):=by rw [←hrel];ring

theorem common_row_zero_label_matrix_bank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k f:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (other original:partialSecondConductor T eta G) (R:RegularCommonRowRelation T eta G hB other original f)
    (A:(dotLin a).ker→ₗ[K]Matrix (Fin 3) (Fin 3) K)
    (L:(dotLin a).ker→ₗ[K](Fin 3→K))
    (hL:∀ v:(dotLin a).ker,∀ i:G,T.maskLin eta R.u i.val*T.alpha (A v) i.val=
        T.maskLin eta k i.val*T.maskLin eta (L v) i.val)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0)
    (hA:∀ v:(dotLin a).ker,∀ i∉G,T.alpha (A v) i=0)
    (v:(dotLin a).ker) (l m:K) (hv:L v=l•R.u+m•R.v)
    (t:Fin 3→K) :
    ((PartialRep T eta G hB t original).val*A v)∈
      labelSpan (K:=K) T.W (commonZeroLabels T eta G R.u R.v):=by
  classical
  let J:=commonZeroLabels T eta G R.u R.v
  let mix:=l•original+m•other
  have hOld:=LinearMap.mem_ker.mp (partial_mask_moment_kernel h eta k G hB hzero t)
  have hMoment:=LinearMap.congr_fun hOld mix
  change (∑ i:G,(T.maskLin eta t i.val*T.maskLin eta k i.val*mix.val i)•T.W i.val)=0 at hMoment
  have hNative:=partial_native_arbitrary_matrix h eta G hB t (A v) original (hA v)
  rw [←hNative,←sub_zero (∑ i:G,(T.alpha (A v) i.val*T.maskLin eta t i.val*original.val i)•T.W i.val),←hMoment,←Finset.sum_sub_distrib]
  let coeff:G→K:=fun i=>T.alpha (A v) i.val*T.maskLin eta t i.val*original.val i-T.maskLin eta t i.val*T.maskLin eta k i.val*mix.val i
  have hcoeff(i:G)(hi:i.val∉J):coeff i=0:=by
    have hh:=cancel_common_row_matrix_moment_off_zero T eta k a G hB other original f R A L hL hm v l m hv i hi
    change T.alpha (A v) i.val*T.maskLin eta t i.val*original.val i-T.maskLin eta t i.val*T.maskLin eta k i.val*(l*original.val i+m*other.val i)=0
    rw [show T.alpha (A v) i.val*T.maskLin eta t i.val*original.val i=T.maskLin eta t i.val*(T.alpha (A v) i.val*original.val i) by ring,hh]
    ring
  simp_rw [←sub_smul]
  apply Submodule.sum_mem
  intro i hi
  by_cases hiJ:i.val∈J
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val,hiJ⟩,rfl⟩)
  · change coeff i•T.W i.val∈_
    rw [hcoeff i hiJ,zero_smul]
    exact Submodule.zero_mem _

theorem q5_common_zero_general_test_bank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k f:Fin 3→K) (ha:a≠0) (hk:k≠0) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (other original:partialSecondConductor T eta G) (R:RegularCommonRowRelation T eta G hB other original f)
    (A:(dotLin a).ker→ₗ[K]Matrix (Fin 3) (Fin 3) K)
    (L:(dotLin a).ker→ₗ[K](Fin 3→K))
    (hL:∀ v:(dotLin a).ker,∀ i:G,T.maskLin eta R.u i.val*T.alpha (A v) i.val=
        T.maskLin eta k i.val*T.maskLin eta (L v) i.val)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0)
    (hA:∀ v:(dotLin a).ker,∀ i∉G,T.alpha (A v) i=0)
    (t:Fin 3→K) (ht:∀ p:(dotLin a).ker,(PartialRep T eta G hB t original).val*A p=Matrix.vecMulVec k p.val) :
    let J:=commonZeroLabels T eta G R.u R.v
    J.Nonempty∧∀ v:(dotLin a).ker,Matrix.vecMulVec k v.val∈labelSpan (K:=K) T.W J:=by
  classical
  let J:=commonZeroLabels T eta G R.u R.v
  have hbank(v:(dotLin a).ker)(hv:L v∈(K∙R.u)⊔(K∙R.v)):Matrix.vecMulVec k v.val∈labelSpan (K:=K) T.W J:=by
    obtain ⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp hv
    obtain ⟨l,hl⟩:=Submodule.mem_span_singleton.mp hx
    obtain ⟨m,hm0⟩:=Submodule.mem_span_singleton.mp hy
    have hxy:L v=l•R.u+m•R.v:=by rw [hl,hm0,he]
    have hh:=common_row_zero_label_matrix_bank h eta a k f G hB other original R A L hL hm hzero hA v l m hxy t
    rwa [ht v] at hh
  have hJ:J.Nonempty:=by
    by_contra hn
    have he:J=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨v,hv0,hv⟩:=nonzero_input_into_relation_plane a R.u R.v ha R.hu R.hv L
    have hz:=hbank v hv
    rw [he] at hz
    have hbot:labelSpan (K:=K) T.W (∅:Finset I)=⊥:=by unfold labelSpan;simp
    rw [hbot,Submodule.mem_bot] at hz
    exact outer_row_vec_ne_zero k v.val hk (fun he=>hv0 (Subtype.ext he)) hz
  refine ⟨hJ,fun v=>hbank v ?_⟩
  obtain ⟨i,hi⟩:=hJ
  have hiG:i∈G:=(Finset.mem_filter.mp hi).1
  have hu0:T.maskLin eta R.u i=0:=(Finset.mem_filter.mp hi).2.1
  have hv0:T.maskLin eta R.v i=0:=(Finset.mem_filter.mp hi).2.2
  let b:Fin 3→K:=(T.U i).mulVec eta
  have hb:b≠0:=by intro hz;apply hm i hiG;rw [T.maskLin_dot];change dotProduct k b=0;rw [hz,dotProduct_zero]
  have hEq: (K∙R.u)⊔(K∙R.v)=(dotLin b).ker:=pair_span_eq_ann R.u R.v b R.hu R.hv hb (by rw [←T.maskLin_dot];exact hu0) (by rw [←T.maskLin_dot];exact hv0)
  rw [hEq]
  have hh:=hL v ⟨i,hiG⟩
  rw [hu0,zero_mul] at hh
  have hl:T.maskLin eta (L v) i=0:=(mul_eq_zero.mp hh.symm).resolve_left (hm i hiG)
  change dotProduct b (L v)=0
  rw [dotProduct_comm,←T.maskLin_dot]
  exact hl


#print axioms common_row_zero_label_matrix_bank
#print axioms q5_common_zero_general_test_bank
end M3Atoms
