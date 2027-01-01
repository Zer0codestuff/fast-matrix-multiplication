import HighHitRowsFast
namespace M3Graph

def highWeakMemo (s:Counts) (A:List Nat) (BList:List (List Nat))
    (table:Nat→List (List Nat)):List Graph:=
  ((List.range BList.length).flatMap fun i=>
    let B:=BList[i]?.getD []
    (listChoices (A.map fun u=>(table u)[i]?.getD [])).map
      (fun M=>highGraph A B s.c (rowEdgeMask M B.length))).filter (degreesOK s)

theorem indexList_exact {α:Type} (L:List α) (d:α):
    (List.range L.length).map (fun i=>L[i]?.getD d)=L:=by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hlen:j<L.length:=by simpa using hj
    simp [List.getElem_map,List.getElem?_eq_getElem hlen]

theorem highWeakMemo_eq (s:Counts) (A:List Nat) (BList:List (List Nat)) (hb:BList=hitRows s.b s.c)
    (table:Nat→List (List Nat)) (ht:∀u∈A,table u=BList.map (rowChoices s.c u)):
    highWeakMemo s A BList table=highWeakAtA s A:=by
  unfold highWeakMemo highWeakAtA
  rw [←hb]
  congr 1
  calc
    _ = (List.range BList.length).flatMap (fun i=>
       let B:=BList[i]?.getD []
       (rowMaskLists s.c A B).map (fun M=>highGraph A B s.c (rowEdgeMask M B.length))) := by
       apply List.flatMap_congr
       intro i hi
       have hi':i<BList.length:=List.mem_range.mp hi
       dsimp only
       unfold rowMaskLists
       have he:A.map (fun u=>(table u)[i]?.getD [])=A.map (fun u=>rowChoices s.c u (BList[i]?.getD [])):=by
         apply List.map_congr_left
         intro u hu
         rw [ht u hu]
         simp [List.getElem?_map,List.getElem?_eq_getElem hi']
       rw [he]
    _ = _ := by
      let F:List Nat→List Graph:=fun B=>(rowMaskLists s.c A B).map (fun M=>highGraph A B s.c (rowEdgeMask M B.length))
      change (List.range BList.length).flatMap (fun i=>F (BList[i]?.getD []))=BList.flatMap F
      calc
        _ = ((List.range BList.length).map (fun i=>BList[i]?.getD [])).flatMap F := by rw [List.flatMap_map]
        _ = _ := by rw [indexList_exact]
end M3Graph
#print axioms M3Graph.highWeakMemo_eq
