import LightAtoms
import CubicWeakBlocks
namespace M3Graph

private theorem cube_match_one (g:Graph) (hb:g.bounded ns333=true)
    (hm:Signal.matchOK Ops.bool ns333 (keyEdges ns333 g)=true)
    (a b v:Nat) (hab:(a,b)∈[(0,1),(1,2),(2,0)])
    (he:∀i<3,∀j<3,g.edge ns333 a i b j=pairEntry 3 v i j):pairMatch 3 3 v=true:=by
  unfold Signal.matchOK at hm
  rw [Ops.all_bool] at hm
  have h:=List.all_eq_true.mp hm (a,b) hab
  rw [Ops.any_bool] at h
  have ha:a<3:=by simp at hab;rcases hab with h|h|h <;> omega
  have hb':b<3:=by simp at hab;rcases hab with h|h|h <;> omega
  have hn:a≠b:=by simp at hab;rcases hab with h|h|h <;> omega
  have hs₁:ns333.size a=3:=by
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> rfl
  have hs₂:ns333.size b=3:=by
    have hh:b=0∨b=1∨b=2:=by omega
    rcases hh with rfl|rfl|rfl <;> rfl
  simp only [vertices,hs₁,hs₂] at h
  obtain ⟨M,hM,hm'⟩:=List.any_eq_true.mp h
  unfold pairMatch
  apply List.any_eq_true.mpr
  refine ⟨M,hM,?_⟩
  rw [Ops.all_bool] at hm'
  apply List.all_eq_true.mpr
  intro ij hij
  have hv:=matchLists_entries _ _ _ M hM ij hij
  have hi:=List.mem_range.mp hv.1;have hj:=List.mem_range.mp hv.2
  have hq:=List.all_eq_true.mp hm' ij hij
  unfold keyEdges at hq
  rw [keyEdge_eq ns333 g hb a ij.1 b ij.2 ha hb' (by rw [hs₁];exact hi) (by rw [hs₂];exact hj),he ij.1 hi ij.2 hj] at hq
  exact hq

theorem cube_match_masks (g:Graph) (hb:g.bounded ns333=true) (hm:Signal.matchOK Ops.bool ns333 (keyEdges ns333 g)=true):
    pairMatch 3 3 g.ab=true ∧ pairMatch 3 3 g.bc=true ∧ pairMatch 3 3 g.ca=true:=by
  refine ⟨cube_match_one g hb hm 0 1 g.ab (by decide) (by intros;rfl),cube_match_one g hb hm 1 2 g.bc (by decide) (by intros;rfl),cube_match_one g hb hm 2 0 g.ca (by decide) (by intros;rfl)⟩

theorem cubicAtA_ca (A:List Nat) (g:Graph) (hg:g∈cubicAtA A):g.ca=transposeRowMask A 3:=by
  obtain ⟨hraw,_⟩:=List.mem_filter.mp hg
  obtain ⟨B,hB,hM⟩:=List.mem_flatMap.mp hraw
  obtain ⟨M,hm,rfl⟩:=List.mem_map.mp hM
  rfl

theorem cube_no_match_A (A:List Nat) (g:Graph) (hg:g∈cubicAtA A) (hb:g.bounded ns333=true)
    (h:pairMatch 3 3 (transposeRowMask A 3)=false):Signal.matchOK Ops.bool ns333 (keyEdges ns333 g)=false:=by
  by_cases hm:Signal.matchOK Ops.bool ns333 (keyEdges ns333 g)=true
  · have hh:=(cube_match_masks g hb hm).2.2
    rw [cubicAtA_ca A g hg,h] at hh
    contradiction
  · simpa using hm

end M3Graph
#print axioms M3Graph.cube_match_masks
#print axioms M3Graph.cube_no_match_A
