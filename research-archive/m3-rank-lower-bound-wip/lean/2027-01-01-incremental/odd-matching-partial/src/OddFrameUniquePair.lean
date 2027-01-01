import OddFrameRelation

/-! Four nonzero reciprocal normals spanning dimension three admit
at most one proportional pair. Deleting either member of a repeated
pair leaves an actual independent three-vector family. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem normals_delete_independent666 (b:Fin 4→V)
    (hspan:Module.finrank K (Submodule.span K (Set.range b))=3)
    (i j:Fin 4) (hij:i≠j) (hprop:b i∈K∙b j):
    LinearIndependent K (fun k:{k:Fin 4 // k≠i}=>b k.val):=by
  classical
  let E:=Submodule.span K (Set.range fun k:{k:Fin 4 // k≠i}=>b k.val)
  have he:Submodule.span K (Set.range b)=E:=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      by_cases hk:k=i
      · subst k
        have hjE:b j∈E:=Submodule.subset_span ⟨⟨j,hij.symm⟩,rfl⟩
        exact (show K∙b j≤E from (Submodule.span_singleton_le_iff_mem _ _).mpr hjE) hprop
      · exact Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact Submodule.subset_span ⟨k.val,rfl⟩
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card {k:Fin 4 // k≠i}≤Module.finrank K E
  rw [←he,hspan]
  fin_cases i <;> decide

theorem normals_repeat_pair_unique666 (b:Fin 4→V) (hb:∀j,b j≠0)
    (hspan:Module.finrank K (Submodule.span K (Set.range b))=3)
    (i j k l:Fin 4) (hij:i≠j) (hkl:k≠l) (hijP:b i∈K∙b j) (hklP:b k∈K∙b l):
    (k=i∧l=j)∨(k=j∧l=i):=by
  classical
  have hli:=normals_delete_independent666 b hspan i j hij hijP
  have hjiP:b j∈K∙b i:=common_nonzero_line _ _ _ (hb i) hijP (Submodule.mem_span_singleton_self _)
  have hlj:=normals_delete_independent666 b hspan j i hij.symm hjiP
  have hhit (u:Fin 4) (hli:LinearIndependent K (fun k:{k:Fin 4 // k≠u}=>b k.val)):
      k=u∨l=u:=by
    by_contra! hne
    let k':{x:Fin 4 // x≠u}:=⟨k,hne.1⟩
    let l':{x:Fin 4 // x≠u}:=⟨l,hne.2⟩
    have hne':k'≠l':=fun he=>hkl (congrArg Subtype.val he)
    have hnot:=hli.notMem_span_image (s:=({l'}:Set {x:Fin 4 // x≠u})) (x:=k') (by simpa using hne')
    exact hnot (by simpa [k',l'] using hklP)
  have hi:=hhit i hli
  have hj:=hhit j hlj
  rcases hi with hk|hl
  · have hl':l=j:=hj.resolve_left (by rw [hk];exact hij)
    exact Or.inl ⟨hk,hl'⟩
  · have hk':k=j:=hj.resolve_right (by rw [hl];exact hij)
    exact Or.inr ⟨hk',hl⟩

#print axioms normals_delete_independent666
#print axioms normals_repeat_pair_unique666
end M3Odd222
