import CHigh222Proof11
import CHigh222Proof14

/-! Canonical source body: HighZeroCell -/

/-! Zero native sandwich on disjoint stations. Direct transverse
cell dimensions force a proportional held pair and an exact plane9
exchange. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter M3Twin
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem one_dim_zero_relation_pair (v:I→(Matrix (Fin 3) (Fin 3) K)) (L:Finset I) (hn:∀i∈L,v i≠0)
    (hd:Module.finrank K (labelSpan (K:=K) v L)=1)
    (c:I → K) (hc:∀i∈L,c i≠0) (hz:∑ i∈L,c i • v i=0):
    ∃i∈L,∃j∈L,i≠j∧∃t:K,v j=t • v i:=by
  classical
  have hL:L.Nonempty:=by
    by_contra hh
    have hb:labelSpan (K:=K) v L=⊥:=by
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro M ⟨i,rfl⟩
      exact False.elim (hh ⟨i,i.property⟩)
    rw [hb,finrank_bot] at hd
    omega
  obtain ⟨i,hi⟩:=hL
  have hj:∃j∈L,i≠j:=by
    by_contra hh
    have hsingle:L={i}:=by
      ext j;constructor
      · intro hj
        apply Finset.mem_singleton.mpr
        by_contra he
        exact hh ⟨j,hj,Ne.symm he⟩
      · intro hj;have he:=Finset.mem_singleton.mp hj;subst j;exact hi
    rw [hsingle,Finset.sum_singleton] at hz
    exact (smul_ne_zero (hc i hi) (hn i hi)) hz
  obtain ⟨j,hj,hij⟩:=hj
  have hiSpan:v i∈labelSpan (K:=K) v L:=Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have hline:K∙v i=labelSpan (K:=K) v L:=by
    apply Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hiSpan)
    rw [hd,finrank_span_singleton (hn i hi)]
  have hjline:v j∈K∙v i:=by rw [hline];exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hjline
  exact ⟨i,hi,j,hj,hij,t,ht.symm⟩

theorem zero_cell_saturation_impossible {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} (hT:T.IsMinimal) (hI:Fintype.card I≤21)
    (p a:(Fin 3 → K)) (hp:p≠0) (hpa:dotProduct p a=0)
    (I₀:Finset I) (h8:I₀.card=8) (hplane:∀i∈I₀,leftApply p (T.U i)=0)
    (G H:Fin 2 → Finset I) (he:G 0∪G 1=H 0∪H 1)
    (hG:∀g,Module.finrank K (labelSpan (K:=K) T.V (G g))=3)
    (hH:Disjoint (labelSpan (K:=K) T.V (H 0)) (labelSpan (K:=K) T.V (H 1)))
    (hcell:∀g h,Module.finrank K (labelSpan (K:=K) T.V (cell G H g h))≤2)
    (hE:∀g i,i∈G g → i∉I₀)
    (r s:Fin 2→(Fin 3 → K)) (hr:∀g,r g≠0) (hs:∀g,s g≠0)
    (hrd:∀g h:Fin 2,g≠h → r g∉K∙(r h)) (hsd:∀g h:Fin 2,g≠h → s g∉K∙(s h))
    (hu:∀g i,i∈G g → leftApply p (T.U i)≠0∧leftApply p (T.U i)∈K∙(r g))
    (hv:∀h i,i∈H h→(T.W i).mulVec a≠0∧(T.W i).mulVec a∈K∙(s h))
    (hKnown:∀i,i∉G 0∪G 1 → leftApply p (T.U i)=0∨(T.W i).mulVec a=0):False:=by
  classical
  obtain ⟨k,hk⟩:=one_dim_cell T.V G H he 0 (hG 0) hH (hcell 0)
  obtain ⟨c,hc,hz⟩:=isolated_sandwich_cell G H he
    (fun i=>leftApply p (T.U i)) (fun i=>(T.W i).mulVec a) r s T.V (⊥:Submodule K (Matrix (Fin 3) (Fin 3) K))
    hr hs hrd hsd hu hv (by intro x y;rw [native_zero_sandwich_V hT.1 p a hpa];exact Submodule.zero_mem _)
    (by intro i hi x y;rcases hKnown i hi with hh|hh <;>simp [hh]) 0 k
  have hz':∑ i∈cell G H 0 k,c i • T.V i=0:=by simpa using hz
  obtain ⟨i,hi,j,hj,hne,t,ht⟩:=one_dim_zero_relation_pair T.V (cell G H 0 k)
    (fun i _=>minimal_V_nonzero T hT i) hk c hc hz'
  have hiG: i∈G 0:=(Finset.mem_inter.mp hi).1
  have hjG: j∈G 0:=(Finset.mem_inter.mp hj).1
  have hiU:=hu 0 i hiG
  have hjU:=hu 0 j hjG
  have hpj:leftApply p (T.U j)∈K∙leftApply p (T.U i):=
    nonzero_line_trans (leftApply p (T.U i)) (leftApply p (T.U j)) (leftApply p (T.U i)) (r 0)
      hiU.1 hjU.1 hiU.2 hjU.2 (Submodule.mem_span_singleton_self _)
  obtain ⟨lam,hlam⟩:=Submodule.mem_span_singleton.mp hpj
  exact pair_exchange_plane9 hT hI p hp I₀ h8 hplane i j hne (hE 0 j hjG) t lam ht hlam.symm

#print axioms one_dim_zero_relation_pair
#print axioms zero_cell_saturation_impossible
end M3High222
