import RegularPointTwoOutputMass
/-! For a right-direction group killed by two independent common-row
responses, the native product on supported physical testers uses only
five omitted labels. Their old station contribution is a single
fixed W vector and the two extras add at most two, giving dim≤1. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I5_right_group_point_test_dim_le_one
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hG:Gᶜ.card=5) (hJG:J⊆G)
    (a s k v f u w:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0) (hv:v≠0)
    (hf:dotProduct f v≠0) (hu:u≠0) (hw:w∉K∙u)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v)
    (hBU:∀ i∈J,T.beta (Matrix.vecMulVec u f) i=0)
    (hBW:∀ i∈J,T.beta (Matrix.vecMulVec w f) i=0):
    Module.finrank K (retainedAlphaSupport T G J)≤1:=by
  classical
  let E:=retainedAlphaSupport T G J
  let S:=activeSlice T (Matrix.vecMulVec a s)
  let H:=Gᶜ\S
  have hH:H.card=2:=by rw [Finset.card_sdiff_of_subset hsub,hG,h3]
  have hsE:E≤pointBank v:=retainedAlphaSupport_pointBank_of_right_line h G J hJG k v hk hV hDir
  obtain ⟨b,d,hd,hrecip⟩:=rankOne_support3_reciprocal h a s ha hs (by simp) h3
  let Z:=∑ i:S,(dotProduct (b i) v*dotProduct f (d i))•T.W i.val
  let L:=(K∙Z)⊔labelSpan (K:=K) T.W H
  have hL:Module.finrank K L≤3:=by
    have hh:=Submodule.finrank_sup_add_finrank_inf_eq (K∙Z) (labelSpan (K:=K) T.W H)
    have hZ:Module.finrank K (K∙Z)≤1:=(finrank_span_le_card _).trans (by simp)
    have hHrank:Module.finrank K (labelSpan (K:=K) T.W H)≤2:=by
      have he:=finrank_range_le_card (R:=K) (fun i:H=>T.W i.val)
      rw [Fintype.card_coe,hH] at he
      exact he
    change Module.finrank K L+_= _ at hh
    omega
  have hNative(t:Fin 3→K)(ht:∀ i∈J,T.beta (Matrix.vecMulVec t f) i=0)
      (A:Matrix (Fin 3) (Fin 3) K)(hA:A∈E):Matrix.vecMulVec t f*A∈L:=by
    obtain ⟨r,hr⟩:=pointBank_outer_exists v A (hsE hA)
    let B:=Matrix.vecMulVec t f
    have hN:=h.mul_eq A B
    rw [←Finset.sum_subset (Finset.subset_univ Gᶜ) (fun i _ hi=>by
      have hI:i∈G:=by simpa using hi
      by_cases hj:i∈J
      · rw [show T.beta B i=0 from ht i hj,mul_zero,zero_smul]
      · rw [(retainedAlphaSupport_iff T G J hJG A).mp hA i hI hj,zero_mul,zero_smul])] at hN
    have hSum:(∑ i∈Gᶜ,(T.alpha A i*T.beta B i)•T.W i)=
        (∑ i∈S,(T.alpha A i*T.beta B i)•T.W i)+∑ i∈H,(T.alpha A i*T.beta B i)•T.W i:=by
      rw [←Finset.sum_sdiff hsub];exact add_comm _ _
    rw [hSum] at hN
    rw [←hN]
    apply Submodule.add_mem
    · have hZ:(∑ i∈S,(T.alpha A i*T.beta B i)•T.W i)=
          (dotProduct r a*dotProduct s t)•Z:=by
        rw [Finset.sum_subtype S (fun _=>Iff.rfl)]
        change (∑ i:S,(T.alpha A i.val*T.beta B i.val)•T.W i.val)=_
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hr,alpha_outer_eval,(hd i).1,Matrix.vecMul_vecMulVec,smul_dotProduct,smul_eq_mul]
        rw [show T.beta B i.val=dotProduct f ((T.V i.val).mulVec t) from beta_outer_column_eval T t f i.val,
          (hd i).2,Matrix.vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul,smul_smul]
        congr 1
        ring
      rw [hZ]
      exact (show K∙Z≤L from le_sup_left) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self Z))
    · apply (show labelSpan (K:=K) T.W H≤L from le_sup_right)
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  have hh:=native_point_bank_two_output_mass E L v f u w hv hf hu hw hsE (hNative u hBU) (hNative w hBW)
  change Module.finrank K E≤1
  omega

#print axioms I5_right_group_point_test_dim_le_one
end M3Atoms
