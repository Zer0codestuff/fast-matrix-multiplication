import RegularDyadNormal
import RegularQ5CommonLeftConnector
/-! Native two-ruling response: outside one fixed right direction the
left ruling is necessarily the distinguished physical line. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem native_two_ruling_common_left_forces_special
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (a k l v:Fin 3→K) (ha:a≠0) (hk:k≠0) (hl:l≠0)
    (hgroup:∀ i,(T.V i).mulVec k∈K∙v∨(T.W i).mulVec a∈K∙l) : K∙l=K∙k:=by
  classical
  let H:=laneAnnihilator (K∙v)
  have hd:=laneAnnihilator_finrank (K∙v)
  rw [Fintype.card_fin] at hd
  have hv:Module.finrank K (K∙v)≤1:=(finrank_span_le_card _).trans (by simp)
  have hH:H≠⊥:=by intro he;change Module.finrank K H+_= _ at hd;rw [he,finrank_bot] at hd;omega
  obtain ⟨s,hs,hs0⟩:=(Submodule.ne_bot_iff _).mp hH
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hs0
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord ha
  let theta:Fin 3→K:=Pi.single j (s j)⁻¹
  let u:Fin 3→K:=Pi.single p (a p)⁻¹
  let A:=Matrix.vecMulVec theta u
  let B:=Matrix.vecMulVec k s
  have ht:dotProduct s theta=1:=by simp [theta,dotProduct_single,mul_inv_cancel₀ hj]
  have hu:dotProduct u a=1:=by simp [u,single_dotProduct,inv_mul_cancel₀ hp]
  have hBA:(B*A).mulVec a=k:=by
    rw [←Matrix.mulVec_mulVec]
    change (Matrix.vecMulVec k s).mulVec ((Matrix.vecMulVec theta u).mulVec a)=k
    have hA:(Matrix.vecMulVec theta u).mulVec a=theta:=by rw [Matrix.vecMulVec_mulVec,hu,op_smul_eq_smul,one_smul]
    rw [hA,Matrix.vecMulVec_mulVec,ht,op_smul_eq_smul,one_smul]
  have hsum:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M.mulVec a) (h.mul_eq A B)
  change (∑ i,(T.alpha A i*T.beta B i)•T.W i).mulVec a=(B*A).mulVec a at hsum
  rw [Matrix.sum_mulVec,hBA] at hsum
  simp_rw [Matrix.smul_mulVec] at hsum
  have hm:k∈K∙l:=by
    rw [←hsum]
    apply Submodule.sum_mem
    intro i hi
    rcases hgroup i with h0|h1
    · have hβ:T.beta B i=0:=by
        rw [show T.beta B i=dotProduct s ((T.V i).mulVec k) from beta_outer_column_eval T k s i]
        exact (Submodule.mem_dualAnnihilator (dotLin s)).mp hs _ h0
      rw [hβ,mul_zero,zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ h1
  symm
  apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
  rw [finrank_span_singleton hk,finrank_span_singleton hl]

theorem RegularResponseRows.projected_two_ruling_left_special
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (a kMask k l:Fin 3→K) (ha:a≠0) (hk:k≠0) (hl:l≠0)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB kMask wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB kMask wg).val=Matrix.vecMulVec k c.g)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hgen:FixedResponderMomentGeneric T eta a k) (hm:∀ i∈G,T.maskLin eta kMask i≠0)
    (b0:Fin 2→K) (hb0:b0≠0)
    (hR:∀ i:G, (T.W i.val).mulVec a∈K∙l∨partialWordVector T eta G wf wg i∈K∙b0) : K∙l=K∙k:=by
  classical
  by_cases hex:∃ j:G,partialWordVector T eta G wf wg j≠0∧partialWordVector T eta G wf wg j∈K∙b0
  · obtain ⟨j,hj0,hj⟩:=hex
    apply native_two_ruling_common_left_forces_special h a k l ((T.V j.val).mulVec k) ha hk hl
    intro i
    by_cases hi:i∈G
    · let i':G:=⟨i,hi⟩
      by_cases hz:partialWordVector T eta G wf wg i'=0
      · left
        have hh:(T.V i).mulVec k=0:=by
          apply c.generic_project_zero_literal heta a k hgen i
          rw [←c.partial_special_projective_values G hB kMask k wf wg hf hg i',hz,smul_zero]
        rw [hh];exact Submodule.zero_mem _
      rcases hR i' with h0|h1
      · exact Or.inr h0
      · left
        apply c.partial_same_word_direction_literal heta G hB a kMask k wf wg hf hg hm hgen i' j
        have he:K∙partialWordVector T eta G wf wg j=K∙b0:=Submodule.eq_of_le_of_finrank_le
          ((Submodule.span_singleton_le_iff_mem _ _).mpr hj) (by rw [finrank_span_singleton hj0,finrank_span_singleton hb0])
        rwa [he]
    · left;rw [hV i hi];exact Submodule.zero_mem _
  · push Not at hex
    apply native_responder_common_left_forces_special h a k l ha hk hl
    intro i
    by_cases hi:i∈G
    · let i':G:=⟨i,hi⟩
      by_cases hz:partialWordVector T eta G wf wg i'=0
      · left
        apply c.generic_project_zero_literal heta a k hgen i
        rw [←c.partial_special_projective_values G hB kMask k wf wg hf hg i',hz,smul_zero]
      · rcases hR i' with h0|h1
        · exact Or.inr h0
        · exact False.elim (hex i' hz h1)
    · exact Or.inl (hV i hi)

#print axioms native_two_ruling_common_left_forces_special
#print axioms RegularResponseRows.projected_two_ruling_left_special
end M3Atoms
