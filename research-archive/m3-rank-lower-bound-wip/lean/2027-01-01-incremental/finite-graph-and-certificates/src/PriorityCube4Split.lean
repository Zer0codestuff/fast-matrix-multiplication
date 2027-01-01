import PriorityCube4Part0
import PriorityCube4Part1
import PriorityCube4Part2
import CubePreferredEarly
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def PriorityCube4_blocks:List (List (List Nat)):=[[[1, 1, 6], [1, 1, 7], [1, 2, 4], [1, 2, 5], [1, 2, 7]], [[1, 3, 4], [1, 3, 5]], [[1, 3, 6], [1, 3, 7], [1, 4, 6]], [[1, 4, 7], [1, 5, 6], [1, 5, 7]], [[1, 6, 6], [1, 6, 7], [1, 7, 7], [3, 3, 4], [3, 3, 5], [3, 3, 7], [3, 4, 4]], [[3, 4, 5], [3, 4, 7], [3, 5, 5], [3, 5, 6], [3, 5, 7], [3, 7, 7], [4, 4, 7], [4, 5, 6]], [[4, 5, 7], [4, 7, 7], [5, 5, 6], [5, 5, 7], [5, 6, 7], [5, 7, 7], [7, 7, 7]]]
def PriorityCube4_reps:List (List Nat):=PriorityCube4_blocks.flatten
def PriorityCube4_stab:List (List Nat):=[[0, 1, 2], [1, 0, 2]]
theorem PriorityCube4_norm : stabCheck 3 [1, 2, 7] hitRows3 PriorityCube4_reps PriorityCube4_stab=true:=by decide
theorem PriorityCube4_cover (g:Graph) (hg:g∈cubePriorityBlock [1, 2, 7] PriorityCube4_reps)
    (ha:acceptKey ns333 (g.key ns333)=true):g.key ns333∈cubeSurvivorKeys:=by
  obtain ⟨Bs,hBs,hg⟩:=cubePriority_mem_blocks [1, 2, 7] PriorityCube4_reps PriorityCube4_blocks rfl g hg
  simp [PriorityCube4_blocks] at hBs
  rcases hBs with h0|h1|h2|h3|h4|h5|h6
  · subst Bs;exact PriorityCube4_b0_cover g hg ha
  · subst Bs;exact PriorityCube4_b1_cover g hg ha
  · subst Bs;exact PriorityCube4_b2_cover g hg ha
  · subst Bs;exact PriorityCube4_b3_cover g hg ha
  · subst Bs;exact PriorityCube4_b4_cover g hg ha
  · subst Bs;exact PriorityCube4_b5_cover g hg ha
  · subst Bs;exact PriorityCube4_b6_cover g hg ha
#print axioms PriorityCube4_norm
#print axioms PriorityCube4_cover
end M3Graph
