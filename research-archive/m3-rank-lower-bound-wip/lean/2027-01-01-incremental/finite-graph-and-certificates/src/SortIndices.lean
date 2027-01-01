import RelabelSem
namespace M3Graph

def rowAt (L : List Nat) (i : Nat) : Nat := L[i]?.getD 0
def sortIndices (L : List Nat) : List Nat :=
  (List.range L.length).mergeSort (fun i j => decide (rowAt L i≤rowAt L j))

theorem range_map_rowAt (L : List Nat) : (List.range L.length).map (rowAt L)=L := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [rowAt,List.getElem?_eq_getElem h2]

theorem sortIndices_perm (L : List Nat) : (sortIndices L).Perm (List.range L.length) :=
  List.mergeSort_perm _ _

theorem sortIndices_valid (L : List Nat) : sortIndices L∈perms L.length :=
  perms_complete _ (sortIndices_perm L)

theorem sortIndices_realizes (L : List Nat) :
    (sortIndices L).map (rowAt L) = L.mergeSort (·≤·) := by
  have hp : ((sortIndices L).map (rowAt L)).Perm L := by
    have hh := (sortIndices_perm L).map (rowAt L)
    rwa [range_map_rowAt] at hh
  have hsB : (sortIndices L).Pairwise (fun i j => decide (rowAt L i≤rowAt L j)) := by
    unfold sortIndices
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    · intro a b
      rcases le_total (rowAt L a) (rowAt L b) with h|h <;> simp [h]
  have hs : (sortIndices L).Pairwise (fun i j => rowAt L i≤rowAt L j) := by
    simpa using hsB
  have hm : ((sortIndices L).map (rowAt L)).Pairwise (·≤·) := by
    exact List.pairwise_map.mpr hs
  have ht : (L.mergeSort (·≤·)).Pairwise (·≤·) :=
    List.pairwise_mergeSort' (r:=(·≤· : Nat→Nat→Prop)) _
  exact List.Perm.eq_of_pairwise' hm ht (hp.trans (List.mergeSort_perm _ _).symm)

end M3Graph
