import CHigh222Proof08

/-! Canonical source body: HighCellWeighted -/

/-! Independent five-label banks make every nonempty full-support
cell response nonzero. Disjoint cell responses cannot share a
fixed nonzero target line. -/
namespace M3High222
open M3Foundation M3Native
open scoped BigOperators
variable {K I X:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem weighted_label_sum_mem (v:I→X) (L:Finset I) (c:I→K):
    ∑ i∈L,c i • v i∈labelSpan (K:=K) v L:=by
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

theorem independent_weighted_cell_nonzero (v:I→X) (G L:Finset I) (hL:L⊆G)
    (hli:LinearIndependent K (fun i:{i // i∈G}=>v i))
    (c:I→K) (hc:∀i∈L,c i≠0) (hn:L.Nonempty):
    (∑ i∈L,c i • v i)≠0:=by
  classical
  intro hz
  let d:{i // i∈G}→K:=fun i=>if i.val∈L then c i else 0
  have he:∑ i:{i // i∈G},d i • v i=0:=by
    calc
      _ = ∑ i∈G,(if i∈L then c i else 0) • v i:=
        (Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>(if i∈L then c i else 0) • v i)).symm
      _ = ∑ i∈L,(if i∈L then c i else 0) • v i:=by
        symm;apply Finset.sum_subset hL
        intro i _ hi;simp [hi]
      _ = ∑ i∈L,c i • v i:=by
        apply Finset.sum_congr rfl
        intro i hi;simp [hi]
      _ = 0:=hz
  obtain ⟨i,hi⟩:=hn
  have hh:=(Fintype.linearIndependent_iff.mp hli) d he ⟨i,hL hi⟩
  exact hc i hi (by simpa [d,hi] using hh)

theorem target_in_nonempty_cell (v:I→X) (G L:Finset I) (hL:L⊆G)
    (hli:LinearIndependent K (fun i:{i // i∈G}=>v i))
    (c:I→K) (hc:∀i∈L,c i≠0) (hn:L.Nonempty) (M:X)
    (hm:∑ i∈L,c i • v i∈K∙M):
    M∈labelSpan (K:=K) v L:=by
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hm
  have hd0:d≠0:=by
    intro hz;apply independent_weighted_cell_nonzero v G L hL hli c hc hn
    rw [←hd,hz,zero_smul]
  have he:d • M∈labelSpan (K:=K) v L:=hd.symm ▸ weighted_label_sum_mem v L c
  exact (Submodule.smul_mem_iff _ hd0).mp he

theorem group_cannot_meet_two (v:I→X) (G H:Fin 2→Finset I)
    (hH:Disjoint (H 0) (H 1)) (g:Fin 2)
    (hli:LinearIndependent K (fun i:{i // i∈G g}=>v i))
    (M:X) (hM:M≠0)
    (c:Fin 2→I→K) (hc:∀h i,i∈cell G H g h→c h i≠0)
    (hm:∀h,∑ i∈cell G H g h,c h i • v i∈K∙M):
    ¬((cell G H g 0).Nonempty∧(cell G H g 1).Nonempty):=by
  intro hh
  have h0:=target_in_nonempty_cell v (G g) (cell G H g 0) Finset.inter_subset_left hli (c 0) (hc 0) hh.1 M (hm 0)
  have h1:=target_in_nonempty_cell v (G g) (cell G H g 1) Finset.inter_subset_left hli (c 1) (hc 1) hh.2 M (hm 1)
  have hd:Disjoint (cell G H g 0) (cell G H g 1):=hH.mono Finset.inter_subset_right Finset.inter_subset_right
  have hs:=independent_subspans_disjoint v (G g) (cell G H g 0) (cell G H g 1)
    Finset.inter_subset_left Finset.inter_subset_left hd hli
  exact hM (Submodule.disjoint_def.mp hs _ h0 h1)

theorem partition_groups_match (G H:Fin 2→Finset I)
    (he:G 0∪G 1=H 0∪H 1) (hG:∀g,(G g).Nonempty)
    (hnoG:∀g,¬((cell G H g 0).Nonempty∧(cell G H g 1).Nonempty))
    (hnoH:∀h,¬((cell H G h 0).Nonempty∧(cell H G h 1).Nonempty)):
    ∀g,∃h,G g=H h:=by
  classical
  intro g
  obtain ⟨i,hi⟩:=hG g
  have hh:i∈cell G H g 0∪cell G H g 1:=by rw [group_cell_cover G H he g];exact hi
  have hGC:∀h, (cell G H g h).Nonempty→G g=cell G H g h:=by
    intro h hn
    have hcover:=group_cell_cover G H he g
    fin_cases h
    · have hnot:¬(cell G H g 1).Nonempty:=fun h=>hnoG g ⟨hn,h⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hnot,Finset.union_empty] at hcover
      exact hcover.symm
    · have hnot:¬(cell G H g 0).Nonempty:=fun h=>hnoG g ⟨h,hn⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hnot,Finset.empty_union] at hcover
      exact hcover.symm
  have hHC:∀h, (cell H G h g).Nonempty→H h=cell H G h g:=by
    intro h hn
    have hcover:=group_cell_cover H G he.symm h
    fin_cases g
    · have hnot:¬(cell H G h 1).Nonempty:=fun h'=>hnoH h ⟨hn,h'⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hnot,Finset.union_empty] at hcover
      exact hcover.symm
    · have hnot:¬(cell H G h 0).Nonempty:=fun h'=>hnoH h ⟨h',hn⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hnot,Finset.empty_union] at hcover
      exact hcover.symm
  rcases Finset.mem_union.mp hh with hi0|hi1
  · have hn:(cell G H g 0).Nonempty:=⟨i,hi0⟩
    have he':cell G H g 0=cell H G 0 g:=Finset.inter_comm _ _
    exact ⟨0,(hGC 0 hn).trans (he'.trans (hHC 0 (he' ▸ hn)).symm)⟩
  · have hn:(cell G H g 1).Nonempty:=⟨i,hi1⟩
    have he':cell G H g 1=cell H G 1 g:=Finset.inter_comm _ _
    exact ⟨1,(hGC 1 hn).trans (he'.trans (hHC 1 (he' ▸ hn)).symm)⟩

#print axioms independent_weighted_cell_nonzero
#print axioms target_in_nonempty_cell
#print axioms group_cannot_meet_two
#print axioms partition_groups_match
end M3High222
