import RegularLinearProductZero
/-! Two independent input directions sent into the same physical
column point by an injective partial response give the entire
eta-annihilator as their row span.  Inactive right-ruling labels
therefore have literal V_i k=0 by the finite generic point guard. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.special_two_rows_inactive_literal
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (a k:Fin 3→K) (hk:k≠0) (hgen:FixedResponderMomentGeneric T eta a k)
    (w:partialSecondConductor T eta G) (hi:Function.Injective (PartialRepInU T eta G hB w))
    (u v:Fin 3→K) (hu:u≠0) (hv:v∉K∙u)
    (h0:(PartialRep T eta G hB u w).val∈pointBank k)
    (h1:(PartialRep T eta G hB v w).val∈pointBank k)
    (i:G) (hz:w.val i=0) : (T.V i.val).mulVec k=0:=by
  obtain ⟨r,hr⟩:=pointBank_outer_exists k _ h0
  obtain ⟨s,hs⟩:=pointBank_outer_exists k _ h1
  let F:=((rightApply (S:=Fin 3) eta).ker).subtype.comp (PartialRepInU T eta G hB w)
  have hFi:Function.Injective F:=Subtype.val_injective.comp hi
  have hF0:F u=Matrix.vecMulVec k r:=hr
  have hF1:F v=Matrix.vecMulVec k s:=hs
  have hr0:r≠0:=by
    intro hz;apply hu;apply hFi;rw [hF0,map_zero,hz,Matrix.vecMulVec_zero]
  have hsp:s∉K∙r:=by
    intro hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
    apply hv
    refine Submodule.mem_span_singleton.mpr ⟨t,hFi ?_⟩
    rw [map_smul,hF0,hF1,←ht,Matrix.vecMulVec_smul]
  have hrEta:dotProduct r eta=0:=by
    have hh:=partialRep_input_zero T eta G hB u w
    rw [hr,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at hh
    exact (smul_eq_zero.mp hh).resolve_right hk
  have hsEta:dotProduct s eta=0:=by
    have hh:=partialRep_input_zero T eta G hB v w
    rw [hs,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at hh
    exact (smul_eq_zero.mp hh).resolve_right hk
  let H:Submodule K (Fin 3→K):=(K∙r)⊔(K∙s)
  have hle:H≤(dotLin eta).ker:=by
    apply sup_le <;> apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    · change dotProduct eta r=0; rwa [dotProduct_comm]
    · change dotProduct eta s=0; rwa [dotProduct_comm]
  have hdim:2≤Module.finrank K H:=by
    have hLI:LinearIndependent K ![r,s]:=by
      rw [LinearIndependent.pair_iff' hr0]
      intro t ht;exact hsp (Submodule.mem_span_singleton.mpr ⟨t,ht⟩)
    have he:Submodule.span K (Set.range ![r,s])=H:=by
      dsimp [H];rw [←Submodule.span_union];congr 1;ext q;simp
    rw [←he,finrank_span_eq_card hLI,Fintype.card_fin]
  have hEq:H=(dotLin eta).ker:=Submodule.eq_of_le_of_finrank_le hle (by rw [dotLin_kernel_finrank_two eta heta];exact hdim)
  let t:=(T.V i.val).mulVec k
  have ht0:dotProduct r t=0:=by
    have hh:=partialRep_beta T eta G hB u w i
    rw [hr,beta_outer_column_eval,hz,mul_zero] at hh
    exact hh
  have ht1:dotProduct s t=0:=by
    have hh:=partialRep_beta T eta G hB v w i
    rw [hs,beta_outer_column_eval,hz,mul_zero] at hh
    exact hh
  have hAnn:H≤(dotLin t).ker:=by
    apply sup_le <;> apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    · change dotProduct t r=0; rwa [dotProduct_comm]
    · change dotProduct t s=0; rwa [dotProduct_comm]
  have hf:c.f∈H:=by rw [hEq];change dotProduct eta c.f=0;rw [dotProduct_comm];exact c.hfeta
  have hg:c.g∈H:=by rw [hEq];change dotProduct eta c.g=0;rw [dotProduct_comm];exact c.hgeta
  apply c.generic_project_zero_literal heta a k hgen i.val
  ext q
  fin_cases q
  · change dotProduct c.f t=0
    rw [dotProduct_comm]
    exact hAnn hf
  · change dotProduct c.g t=0
    rw [dotProduct_comm]
    exact hAnn hg

#print axioms RegularResponseRows.special_two_rows_inactive_literal
end M3Atoms
