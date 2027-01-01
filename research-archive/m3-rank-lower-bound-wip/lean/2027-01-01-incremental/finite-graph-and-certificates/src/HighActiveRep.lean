import HighStabilizer
import HighActiveRows
namespace M3Graph

def highMemoActiveRepRows (A:List Nat) (BList reps:List (List Nat)) (table:Nat→List (List Nat)):List (List Nat):=
  (highMemoActiveRows A BList table).filter (fun B=>reps.contains B)

private theorem nonempty_row_choices {α:Type} (L:List (List α)) (M:List α) (h:M∈listChoices L):
    ∀xs∈L,xs.isEmpty=false:=by
  induction L generalizing M with
  | nil=>simp
  | cons a as ih=>
    change M∈a.flatMap (fun x=>(listChoices as).map (x::·)) at h
    obtain ⟨x,hx,hxM⟩:=List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hxM
    intro xs hxs
    rcases List.mem_cons.mp hxs with rfl|hs
    · cases xs with
      | nil=>simp at hx
      | cons a as=>rfl
    · exact ih y hy xs hs

theorem high_forced_mem_active_rep_blocks (s:Counts) (A:List Nat) (BList reps:List (List Nat)) (table:Nat→List (List Nat))
    (hsub:∀B∈reps,B∈BList) (ht:∀u∈A,table u=BList.map (rowChoices s.c u))
    (blocks:List (List (List Nat))) (he:highMemoActiveRepRows A BList reps table=blocks.flatten)
    (g:Graph) (hg:g∈highForcedWeakBlock s A reps):∃Bs∈blocks,g∈highForcedWeakBlock s A Bs:=by
  obtain ⟨hm,hf⟩:=List.mem_filter.mp hg
  obtain ⟨B,hB,hM⟩:=List.mem_flatMap.mp hm
  obtain ⟨hraw,hd⟩:=List.mem_filter.mp hM
  obtain ⟨M,hM',rfl⟩:=List.mem_map.mp hraw
  obtain ⟨i,hi,heB⟩:=List.mem_iff_getElem.mp (hsub B hB)
  have hiR:i∈List.range BList.length:=List.mem_range.mpr hi
  have hB':BList[i]?.getD []=B:=by rw [List.getElem?_eq_getElem hi];simpa using heB
  have hactive:B∈highMemoActiveRows A BList table:=by
    unfold highMemoActiveRows
    apply List.mem_map.mpr
    refine ⟨i,List.mem_filter.mpr ⟨hiR,?_⟩,hB'⟩
    apply List.all_eq_true.mpr
    intro u hu
    rw [ht u hu,List.getElem?_map,List.getElem?_eq_getElem hi]
    simp only [Option.map_some,Option.getD_some]
    rw [heB]
    have hh:=nonempty_row_choices (A.map (fun u=>rowChoices s.c u B)) M hM' _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
    simp [hh]
  have hmem:B∈highMemoActiveRepRows A BList reps table:=List.mem_filter.mpr ⟨hactive,List.contains_iff_mem.mpr hB⟩
  rw [he] at hmem
  obtain ⟨Bs,hBs,hBB⟩:=List.mem_flatten.mp hmem
  refine ⟨Bs,hBs,List.mem_filter.mpr ⟨?_,hf⟩⟩
  exact List.mem_flatMap.mpr ⟨B,hBB,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨M,hM',rfl⟩,hd⟩⟩
end M3Graph
#print axioms M3Graph.high_forced_mem_active_rep_blocks
