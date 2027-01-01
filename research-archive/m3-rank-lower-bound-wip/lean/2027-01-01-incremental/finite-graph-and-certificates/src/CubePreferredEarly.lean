import FastCubePriorityCert
namespace M3Graph

def cubePriorityEarly (A:List Nat) (Bs:List (List Nat)) : List Graph:=
  if pairMatch 3 3 (transposeRowMask A 3) && decide (cubePriority A≤cubePairScore (transposeRowMask A 3)) then
    (Bs.filter fun B=>pairMatch 3 3 (rowEdgeMask B 3) && decide (cubePriority A≤cubePairScore (rowEdgeMask B 3))).flatMap fun B=>
      ((rowMaskLists 3 A B).map (fun M=>highGraph A B 3 (rowEdgeMask M B.length))).filter
        (fun g=>decide (cubePriority A≤cubePairScore g.ab) && pairMatch 3 3 g.ab && degreesOK ns333 g && g.forcedEdge ns333)
  else []

theorem cubePriority_early_mem (A:List Nat) (Bs:List (List Nat)) (g:Graph)
    (hg:g∈cubePriorityBlock A Bs):g∈cubePriorityEarly A Bs:=by
  obtain ⟨hg,hp⟩:=List.mem_filter.mp hg
  unfold cubicFastBlock at hg
  split at hg
  · rename_i hca
    obtain ⟨B,hB,hg⟩:=List.mem_flatMap.mp hg
    obtain ⟨hB,hbc⟩:=List.mem_filter.mp hB
    obtain ⟨hg,hgood⟩:=List.mem_filter.mp hg
    obtain ⟨M,hM,rfl⟩:=List.mem_map.mp hg
    simp only [cubePreferred,highGraph,Bool.and_eq_true] at hp
    unfold cubePriorityEarly
    have hh : cubePriority A≤cubePairScore (transposeRowMask A 3) := of_decide_eq_true hp.2
    simp only [hca,hh,decide_true,Bool.true_and,if_true]
    apply List.mem_flatMap.mpr
    refine ⟨B,List.mem_filter.mpr ⟨hB,by simp [hbc,show cubePriority A≤cubePairScore (rowEdgeMask B 3) from of_decide_eq_true hp.1.2]⟩,?_⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨M,hM,rfl⟩,by have hgood' := hgood; simp only [highGraph,Bool.and_eq_true] at hgood'; simp only [highGraph,Bool.and_eq_true]; exact ⟨⟨⟨hp.1.1,hgood'.1.1⟩,hgood'.1.2⟩,hgood'.2⟩⟩
  · simp at hg

theorem fast_cube_priority_early_cover (A:List Nat) (Bs:List (List Nat)) (W:List FastCubeEntry)
    (he:W.map FastCubeEntry.graph=cubePriorityEarly A Bs) (hc:W.all FastCubeEntry.check=true):
    ∀g∈cubePriorityBlock A Bs,acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  intro g hg ha
  have hh:=cubePriority_early_mem A Bs g hg
  rw [←he] at hh
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hh
  exact p.cover (List.all_eq_true.mp hc p hp) ha
end M3Graph
#print axioms M3Graph.cubePriority_early_mem
#print axioms M3Graph.fast_cube_priority_early_cover
