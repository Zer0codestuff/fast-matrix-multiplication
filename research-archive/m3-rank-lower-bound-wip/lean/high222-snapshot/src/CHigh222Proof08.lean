import CHigh222Proof07
import NativeFourSupport

/-! Canonical source body: HighCellPartition -/

/-! Two transverse direct partitions, each cell bounded by dimension
2, force a one-dimensional nonempty cell. Separate finite label
partition lemmas are reused by all three high222 keys. -/
namespace M3High222
open M3Foundation M3Native
variable {K I X:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

noncomputable def cell (G H:Fin 2→Finset I) (g h:Fin 2):Finset I:=G g∩H h

theorem literal_span_mono (v:I→X) {G H:Finset I} (h:G⊆H):
    labelSpan (K:=K) v G≤labelSpan (K:=K) v H:=by
  apply Submodule.span_le.mpr
  rintro M ⟨i,rfl⟩
  exact Submodule.subset_span ⟨⟨i,h i.property⟩,rfl⟩

theorem group_cell_cover (G H:Fin 2→Finset I)
    (he:G 0∪G 1=H 0∪H 1) (g:Fin 2):cell G H g 0∪cell G H g 1=G g:=by
  ext i
  simp only [cell,Finset.mem_union,Finset.mem_inter]
  constructor
  · rintro (⟨h,_⟩|⟨h,_⟩) <;>exact h
  · intro hi
    have hh:i∈G 0∪G 1:=by fin_cases g;exact Finset.mem_union_left _ hi;exact Finset.mem_union_right _ hi
    rw [he] at hh
    rcases Finset.mem_union.mp hh with h|h
    · exact Or.inl ⟨hi,h⟩
    · exact Or.inr ⟨hi,h⟩

theorem one_dim_cell (v:I→X) (G H:Fin 2→Finset I)
    (he:G 0∪G 1=H 0∪H 1) (g:Fin 2)
    (hG:Module.finrank K (labelSpan (K:=K) v (G g))=3)
    (hH:Disjoint (labelSpan (K:=K) v (H 0)) (labelSpan (K:=K) v (H 1)))
    (hcell:∀h,Module.finrank K (labelSpan (K:=K) v (cell G H g h))≤2):
    ∃h:Fin 2,Module.finrank K (labelSpan (K:=K) v (cell G H g h))=1:=by
  let X₀:=labelSpan (K:=K) v (cell G H g 0)
  let X₁:=labelSpan (K:=K) v (cell G H g 1)
  have hdis:Disjoint X₀ X₁:=hH.mono (literal_span_mono v Finset.inter_subset_right) (literal_span_mono v Finset.inter_subset_right)
  have hsup:X₀⊔X₁=labelSpan (K:=K) v (G g):=by
    rw [←labelSpan_union,group_cell_cover G H he g]
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq X₀ X₁
  rw [hsup,hG,hdis.eq_bot,finrank_bot,add_zero] at hd
  have h0:Module.finrank K X₀≤2:=hcell 0
  have h1:Module.finrank K X₁≤2:=hcell 1
  by_cases hx:Module.finrank K X₀=1
  · exact ⟨0,hx⟩
  · exact ⟨1,by change Module.finrank K X₁=1;omega⟩

theorem independent_subspans_disjoint (v:I→X) (G L R:Finset I)
    (hL:L⊆G) (hR:R⊆G) (hd:Disjoint L R)
    (hli:LinearIndependent K (fun i:{i // i∈G}=>v i)):
    Disjoint (labelSpan (K:=K) v L) (labelSpan (K:=K) v R):=by
  let f: {i // i∈G}→X:=fun i=>v i
  let SL:Set {i // i∈G}:={i | i.val∈L}
  let SR:Set {i // i∈G}:={i | i.val∈R}
  have he:labelSpan (K:=K) v L=Submodule.span K (f '' SL):=by
    unfold labelSpan
    congr 1
    ext x;constructor
    · rintro ⟨i,rfl⟩;exact ⟨⟨i.val,hL i.property⟩,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i.val,hi⟩,rfl⟩
  have he':labelSpan (K:=K) v R=Submodule.span K (f '' SR):=by
    unfold labelSpan
    congr 1
    ext x;constructor
    · rintro ⟨i,rfl⟩;exact ⟨⟨i.val,hR i.property⟩,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i.val,hi⟩,rfl⟩
  rw [he,he']
  apply hli.disjoint_span_image
  exact Set.disjoint_left.mpr (fun i hi hj=>Finset.disjoint_left.mp hd hi hj)

#print axioms group_cell_cover
#print axioms one_dim_cell
#print axioms independent_subspans_disjoint
end M3High222
