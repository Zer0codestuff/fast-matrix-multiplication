import RegularQ6GroupClosure
/-! The projected rank-two literal-group contradiction also works at
q5 with inactive labels.  Generic pair-plane avoidance makes every
zero projected responder a literal zero V_i k, so it contributes no
native term at any physical probe. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I : Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.generic_project_zero_literal
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0)
    (a k:Fin 3→K) (hgen:FixedResponderMomentGeneric T eta a k) (i:I)
    (hz:c.project ((T.V i).mulVec k)=0) : (T.V i).mulVec k=0 := by
  have hh:(T.V i).mulVec k∈c.project.ker:=hz
  rw [c.project_ker heta] at hh
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
  by_cases ht0:t=0
  · rw [ht0,zero_smul] at ht;exact ht.symm
  · exfalso
    apply hgen.1 i i
    rw [sup_idem]
    exact Submodule.mem_span_singleton.mpr ⟨t⁻¹,by rw [←ht,smul_smul,inv_mul_cancel₀ ht0,one_smul]⟩

theorem RegularResponseRows.projected_rank_two_active_pair_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (a kMask k:Fin 3→K) (ha:a≠0) (hk:k≠0)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB kMask wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB kMask wg).val=Matrix.vecMulVec k c.g)
    (hzero:∀ (w : partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB kMask w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hgen:FixedResponderMomentGeneric T eta a k)
    (hm:∀ i∈G,T.maskLin eta kMask i≠0)
    (j0 j1:G) (hj0:(T.W j0.val).mulVec a≠0)
    (hj1:(T.W j1.val).mulVec a∉K∙(T.W j0.val).mulVec a)
    (hb0:partialWordVector T eta G wf wg j0≠0) (hb1:partialWordVector T eta G wf wg j1≠0)
    (hL:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))≤2) : False := by
  let l:G→Fin 3→K:=fun i=>(T.W i.val).mulVec a
  let b:=partialWordVector T eta G wf wg
  obtain ⟨p,q,hp0,hp1,hq0,hq1⟩:=dual_probes_of_nonprop (l j0) (l j1) hj0 hj1
  have hlines (i:G) (hi:l i≠0) (hbi:b i≠0) : b i∈K∙b j0∨b i∈K∙b j1:=
    dyadTwo_right_lines l b j0 j1 p q hp0 hp1 hq0 hq1 hb0 hb1 hL i hi hbi
  have hproj (i:G) (hi:b i≠0):c.project ((T.V i.val).mulVec k)≠0:=by
    rw [←c.partial_special_projective_values G hB kMask k wf wg hf hg i]
    exact smul_ne_zero (hm i.val i.property) hi
  have hnil (i:G) (hi:b i=0): (T.V i.val).mulVec k=0:=by
    apply c.generic_project_zero_literal heta a k hgen i.val
    rw [←c.partial_special_projective_values G hB kMask k wf wg hf hg i,show partialWordVector T eta G wf wg i=0 from hi,smul_zero]
  by_cases hsame:b j1∈K∙b j0
  · apply c.fixed_single_literal_group_impossible G hB a kMask k ha hk wf wg hf hg hzero hV hgen j0 (hproj j0 hb0)
    intro i hi
    by_cases hbi:b i=0
    · rw [hnil i hbi];exact Submodule.zero_mem _
    · apply c.partial_same_word_direction_literal heta G hB a kMask k wf wg hf hg hm hgen i j0
      rcases hlines i hi hbi with h0|h1
      · exact h0
      · exact ((Submodule.span_singleton_le_iff_mem _ _).mpr hsame) h1
  · have hsep:c.project ((T.V j1.val).mulVec k)∉K∙c.project ((T.V j0.val).mulVec k):=by
      intro hh
      rw [←c.partial_special_projective_values G hB kMask k wf wg hf hg j1,
        ←c.partial_special_projective_values G hB kMask k wf wg hf hg j0] at hh
      obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hh
      apply hsame
      refine Submodule.mem_span_singleton.mpr ⟨(T.maskLin eta kMask j1.val)⁻¹*(s*T.maskLin eta kMask j0.val),?_⟩
      rw [mul_smul,←smul_smul,hs,smul_smul,inv_mul_cancel₀ (hm j1.val j1.property),one_smul]
    apply c.fixed_two_literal_groups_impossible heta G hB a kMask k ha hk wf wg hf hg hzero hV hgen j0 j1 (hproj j0 hb0) hsep
    intro i hi
    by_cases hbi:b i=0
    · rw [hnil i hbi];exact Or.inl (Submodule.zero_mem _)
    · rcases hlines i hi hbi with h0|h1
      · exact Or.inl (c.partial_same_word_direction_literal heta G hB a kMask k wf wg hf hg hm hgen i j0 h0)
      · exact Or.inr (c.partial_same_word_direction_literal heta G hB a kMask k wf wg hf hg hm hgen i j1 h1)

#print axioms RegularResponseRows.generic_project_zero_literal
#print axioms RegularResponseRows.projected_rank_two_active_pair_impossible
end M3Atoms
