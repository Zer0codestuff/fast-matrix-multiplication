import NormalDoubleComplement
import NormalTripleReciprocity
/-! In dimension three the rank-one complement tests can be chosen from
two physical row directions spanning the annihilator of eta. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem normal_triple_choose_complement
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta)) :
    ∃ D:NormalComplement (J:=Fin 3) N,∃ r theta:Fin 2→Fin 3→K,
      LinearIndependent K r∧(∀ j,dotProduct (r j) eta=0)∧
      (∀ j,dotProduct (D.s j) eta=0)∧
      (∀ j k,dotProduct (r j) (theta k)=if j=k then 1 else 0) := by
  classical
  let H:Submodule K (Fin 3→K):=(dotLin eta).ker
  have hH:Module.finrank K H=2:=normal_perp_dim_two eta heta0
  have hH0:H≠⊥:=by intro he; rw [he,finrank_bot] at hH; omega
  obtain ⟨t,ht,ht0⟩:=H.ne_bot_iff.mp hH0
  obtain ⟨s,hs,hli,hspan⟩:=pair_basis_of_nonzero H hH t ht ht0
  have hs0:dotProduct s eta=0:=by
    have hh:dotProduct eta s=0:=LinearMap.mem_ker.mp hs
    rwa [dotProduct_comm] at hh
  have ht0':dotProduct t eta=0:=by
    have hh:dotProduct eta t=0:=LinearMap.mem_ker.mp ht
    rwa [dotProduct_comm] at hh
  have htop:=normalEval_pair_top_disjoint N eta s t heta0 heta hspan.symm
  let X:Set (Module.Dual K N):= (normalEvalLin N s).range ∪ (normalEvalLin N t).range
  have hX:Submodule.span K X=⊤:=by
    change Submodule.span K ((↑(normalEvalLin N s).range:Set (Module.Dual K N))∪(↑(normalEvalLin N t).range:Set (Module.Dual K N)))=⊤
    rw [Submodule.span_union,Submodule.span_eq,Submodule.span_eq,htop]
  have hd:Module.finrank K (Submodule.span K X)=3:=by rw [hX,finrank_top,Subspace.dual_finrank_eq,hN]
  obtain ⟨v,hv,_,hli'⟩:=Submodule.exists_fun_fin_finrank_span_eq K X
  let e:=finCongr hd.symm
  let f:Fin 3→Module.Dual K N:=v ∘ e
  have hf:LinearIndependent K f:=hli'.comp _ e.injective
  have hrep (j:Fin 3):∃ r' a':Fin 3→K,(r'=s∨r'=t)∧normalEvalLin N r' a'=f j:=by
    have hh:=hv (e j)
    change f j∈X at hh
    rcases hh with hh|hh
    · obtain ⟨a,ha⟩:=hh
      exact ⟨s,a,Or.inl rfl,ha⟩
    · obtain ⟨a,ha⟩:=hh
      exact ⟨t,a,Or.inr rfl,ha⟩
  choose r' a' hr' ha' using hrep
  have hspan':Submodule.span K (Set.range f)=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hf,Fintype.card_fin,Subspace.dual_finrank_eq,hN]
  let B0:=Module.Basis.mk hf (by rw [hspan'])
  let B:=B0.dualBasis.map (Module.evalEquiv K N).symm
  have hB (j k:Fin 3):f j (B k)=if j=k then 1 else 0 := by
    have hh:B0 j=f j:=by simp [B0]
    rw [← hh]
    change B0 j ((Module.evalEquiv K N).symm (B0.dualBasis k))=_
    rw [Module.apply_evalEquiv_symm_apply,Module.Basis.dualBasis_apply_self]
  let D:NormalComplement (J:=Fin 3) N:={
    basis:=B
    a:=a'
    s:=r'
    dual:=by
      intro j k
      have hh:=hB j k
      rw [← ha' j,normalEvalLin_trace] at hh
      exact hh }
  obtain ⟨x,y,hxs,hxt,hys,hyt⟩:=dual_pair s t hli
  refine ⟨D,![s,t],![x,y],hli,?_,?_,?_⟩
  · intro j; fin_cases j <;> first | exact hs0 | exact ht0'
  · intro j
    change dotProduct (r' j) eta=0
    rcases hr' j with he|he <;> rw [he] <;> assumption
  · intro j k
    fin_cases j <;> fin_cases k
    · exact (dotProduct_comm s x).trans hxs
    · exact (dotProduct_comm s y).trans hys
    · exact (dotProduct_comm t x).trans hxt
    · exact (dotProduct_comm t y).trans hyt

#print axioms normal_triple_choose_complement
end M3Foundation
