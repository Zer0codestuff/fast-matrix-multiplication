import RegularI5GroupCompression
/-! The only possible pure right group with an inactive label has
three active labels, left dimension one, literal U span two, and
literal exterior row span one. These counts follow from actual
subtotal compression, not from an unsupported active dual selector
condition at the inactive label. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I5_inactive_single_group_profile
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I≤21)
    (hAtoms:(cAtoms T).card≤1) (G J:Finset I) (hG:Gᶜ.card=5) (hJG:J⊆G) (hJ:J.card≤3)
    (a s k v:Fin 3→K) (ha:a≠0) (hs:s≠0) (hv:v≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v) (hNZ:∀ i∈J,(T.V i).mulVec k≠0)
    (hExt:∀ i∈G,Matrix.vecMul k (T.U i)≠0)
    (z:I) (hzG:z∈G) (hz:(T.V z).mulVec k=0)
    (hZ:∀ i∈G,(T.V i).mulVec k=0→i=z)
    (C:Fin 1→Matrix (Fin 3) (Fin 3) K) (e:Fin 1→J)
    (hC:∀ j,(C j).mulVec k=0∧Matrix.vecMul k (C j)=0)
    (hOff:∀ j i,i∈G→i∉J→(T.V i).mulVec k=0∨T.gamma (C j) i=0)
    (hDelta:∀ j l,T.gamma (C j) (e l).val=if j=l then 1 else 0):
    J.card=3 ∧ Module.finrank K (labelSpan (K:=K) T.U J)=2 ∧
      Module.finrank K ((labelSpan (K:=K) T.U J).map (leftApply (Q:=Fin 3) k))=1 :=by
  classical
  let L:=insert z J
  let U:=labelSpan (K:=K) T.U J
  let U':=labelSpan (K:=K) T.U L
  let P:=leftApply (Q:=Fin 3) k
  let i:=(e 0).val
  have hiJ:i∈J:=(e 0).property
  have hiG:i∈G:=hJG hiJ
  have hL:L⊆G:=Finset.insert_subset hzG hJG
  have hiL:i∈L:=Finset.mem_insert_of_mem hiJ
  have hN:T.gamma (C 0) i≠0:=by change T.gamma (C 0) (e 0).val≠0;rw [hDelta,if_pos rfl];exact one_ne_zero
  have hZero(g:I)(hg:g∈G)(hn:g∉L):T.gamma (C 0) g=0:=by
    rcases hOff 0 g hg (fun he=>hn (Finset.mem_insert_of_mem he)) with he|he
    · exact False.elim (hn (hZ g hg he ▸ Finset.mem_insert_self _ _))
    · exact he
  have hUr:=right_group_Urank_bound_with_inactive hm.1 G J hJG k v hv hV hDir hNZ 1 C e (fun j=>(hC j).1) hOff hDelta
  have hIns:=literal_group_insert_rank_le T J z
  have hExtL:=literal_group_map_positive_of_label T L k i hiL (hExt i hiG)
  change Module.finrank K U+1≤J.card at hUr
  change Module.finrank K U'≤Module.finrank K U+1 at hIns
  change 1≤Module.finrank K (U'.map P) at hExtL
  have hStrict:Module.finrank K (U'.map P)+1<Module.finrank K U':=by
    by_contra! hBad
    exact I5_group_simple_compression_impossible hm hi hAtoms G L hG hL a s k ha hs h3 hsub
      (C 0) (hC 0).2 hU hZero i hiG hN hBad
  have hUle:U≤U':=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨⟨j.val,Finset.mem_insert_of_mem j.property⟩,rfl⟩
  have hPdim:Module.finrank K (U.map P)≤1:=by
    have hh:=Submodule.finrank_mono (Submodule.map_mono (f:=P) hUle)
    omega
  have hPpos:=literal_group_map_positive_of_label T J k i hiJ (hExt i hiG)
  change 1≤Module.finrank K (U.map P) at hPpos
  change J.card=3 ∧ Module.finrank K U=2 ∧ Module.finrank K (U.map P)=1
  exact ⟨by omega,by omega,by omega⟩

#print axioms I5_inactive_single_group_profile
end M3Atoms
