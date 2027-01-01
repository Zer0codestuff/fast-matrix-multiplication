import DualMatroidParallel

/-! A nontrivial projected-vector parallelism class across at least
four labels forces six zero quotient columns in the rank-three
10-label case. This is the exact matroid step in the common-top
exclusion; no matroid library or unproved combinatorial axiom. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I X Y:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable [AddCommGroup Y] [Module K Y]

theorem line_mem_symm_nonzero (x y:Y) (hx:x≠0) (h:x∈K∙y):y∈K∙x:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  have hc':c≠0:=by intro he;apply hx;rw [←hc,he,zero_smul]
  refine Submodule.mem_span_singleton.mpr ⟨c⁻¹,?_⟩
  rw [←hc,smul_smul,inv_mul_cancel₀ hc',one_smul]

theorem line_mem_trans (x y z:Y) (hxy:x∈K∙y) (hyz:y∈K∙z):x∈K∙z:=by
  have hle:K∙y≤K∙z:=(Submodule.span_singleton_le_iff_mem y _).mpr hyz
  exact hle hxy

theorem nonprop_triple (a b c:Y) (hab:a∉K∙b) (hc:c≠0):c∉K∙a∨c∉K∙b:=by
  by_contra hn
  push_neg at hn
  exact hab (line_mem_trans _ _ _ (line_mem_symm_nonzero c a hc hn.1) hn.2)

theorem dual_class_parallel_all (u:I→X) (v:I→Y) (G:Finset I)
    (hv:∀i∈G,v i≠0) (hlo:∀i∈G,coeffEval (K:=K) u i≠0)
    (hdrop:∀i∈G,∀j∈G,v i∉K∙v j→
      Module.finrank K (complementSpan (K:=K) u {i,j})<Module.finrank K (Submodule.span K (Set.range u)))
    (a b:I) (ha:a∈G) (hb:b∈G) (hab:v a∉K∙v b):
    ∀i∈G,∃c:K,coeffEval (K:=K) u i=c • coeffEval (K:=K) u a:=by
  have hab':a≠b:=by intro he;subst a;exact hab (Submodule.subset_span (by simp))
  obtain ⟨c,hc,he⟩:=pair_eval_parallel_of_primal_drop (K:=K) u a b hab' (hdrop a ha b hb hab) (hlo a ha) (hlo b hb)
  have he':coeffEval (K:=K) u b=c⁻¹ • coeffEval (K:=K) u a:=by rw [he,smul_smul,inv_mul_cancel₀ hc,one_smul]
  intro i hi
  rcases nonprop_triple (v a) (v b) (v i) hab (hv i hi) with hiA|hiB
  · have hia:i≠a:=by intro e;subst i;exact hiA (Submodule.subset_span (by simp))
    obtain ⟨d,hd,hd'⟩:=pair_eval_parallel_of_primal_drop (K:=K) u i a hia (hdrop i hi a ha hiA) (hlo i hi) (hlo a ha)
    exact ⟨d,hd'⟩
  · have hib:i≠b:=by intro e;subst i;exact hiB (Submodule.subset_span (by simp))
    obtain ⟨d,hd,hd'⟩:=pair_eval_parallel_of_primal_drop (K:=K) u i b hib (hdrop i hi b hb hiB) (hlo i hi) (hlo b hb)
    exact ⟨d*c⁻¹,by rw [hd',he',smul_smul]⟩

theorem dual_class_six_zero (u:I→X) (v:I→Y) (G:Finset I)
    (hI:Fintype.card I=10) (hu:Module.finrank K (Submodule.span K (Set.range u))=3)
    (hG:4≤G.card) (hv:∀i∈G,v i≠0) (hlo:∀i∈G,coeffEval (K:=K) u i≠0)
    (hdrop:∀i∈G,∀j∈G,v i∉K∙v j→
      Module.finrank K (complementSpan (K:=K) u {i,j})<Module.finrank K (Submodule.span K (Set.range u)))
    (a b:I) (ha:a∈G) (hb:b∈G) (hab:v a∉K∙v b):
    (Finset.univ\G).card=6∧∀i∉G,u i=0:=by
  classical
  have hparallel:=dual_class_parallel_all u v G hv hlo hdrop a b ha hb hab
  have hr:=all_eval_parallel_restrict_rank (K:=K) u G a hparallel
  have hf:=kerRestrict_rank_formula (K:=K) u G
  have hzero:Module.finrank K (complementSpan (K:=K) u G)=0:=by omega
  have hcard:G.card=4:=by omega
  have hcomp:complementSpan (K:=K) u G=⊥:=Submodule.finrank_eq_zero.mp hzero
  constructor
  · rw [Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ G),Finset.card_univ,hI,hcard]
  · intro i hi
    have hm:u i∈complementSpan (K:=K) u G:=Submodule.subset_span ⟨⟨i,by simp [hi]⟩,rfl⟩
    rw [hcomp] at hm
    simpa using hm

#print axioms dual_class_parallel_all
#print axioms dual_class_six_zero
end M3TwoTriangle
