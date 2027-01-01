import HighMemo44
import BFastGraphEngine
namespace M3Graph

def highMemoActiveRows (A:List Nat) (BList:List (List Nat)) (table:Nat→List (List Nat)):List (List Nat):=
  ((List.range BList.length).filter fun i=>A.all (fun u=> !((table u)[i]?.getD []).isEmpty)).map (fun i=>BList[i]?.getD [])

private theorem listChoices_nonempty_rows {α:Type} (L:List (List α)) (M:List α) (h:M∈listChoices L):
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

theorem high_weak_mem_active_block (s:Counts) (A:List Nat) (BList:List (List Nat)) (table:Nat→List (List Nat))
    (hb:hitRows s.b s.c=BList) (ht:∀u∈A,table u=BList.map (rowChoices s.c u))
    (blocks:List (List (List Nat))) (he:highMemoActiveRows A BList table=blocks.flatten)
    (g:Graph) (hg:g∈highAtAPruned s A):∃Bs∈blocks,g∈highWeakBlock s A Bs:=by
  have hw:=highAtAPruned_subset_weak s A g hg
  obtain ⟨hm,hd⟩:=List.mem_filter.mp hw
  obtain ⟨B,hB,hM⟩:=List.mem_flatMap.mp hm
  obtain ⟨M,hM',rfl⟩:=List.mem_map.mp hM
  rw [hb] at hB
  obtain ⟨i,hi,heB⟩:=List.mem_iff_getElem.mp hB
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
    have heB':BList[i]=B:=heB
    rw [heB']
    have hh:=listChoices_nonempty_rows (A.map (fun u=>rowChoices s.c u B)) M hM' _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
    simp [hh]
  rw [he] at hactive
  obtain ⟨Bs,hBs,hBB⟩:=List.mem_flatten.mp hactive
  exact ⟨Bs,hBs,List.mem_flatMap.mpr ⟨B,hBB,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨M,hM',rfl⟩,hd⟩⟩⟩
end M3Graph
#print axioms M3Graph.high_weak_mem_active_block
