import PriorityCube3Part0
import PriorityCube3Part1
import PriorityCube3Part2
import PriorityCube3Part3
import PriorityCube3Part4
import PriorityCube3Part5
import PriorityCube3Part6
import CubePreferredEarly
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def PriorityCube3_blocks:List (List (List Nat)):=[[[1, 1, 6], [1, 1, 7]], [[1, 2, 4]], [[1, 2, 5]], [[1, 2, 6]], [[1, 2, 7]], [[1, 3, 4]], [[1, 3, 5], [1, 3, 6], [1, 3, 7]], [[1, 4, 6]], [[1, 4, 7], [1, 5, 6], [1, 5, 7]], [[1, 6, 6]], [[1, 6, 7], [1, 7, 7], [2, 2, 5], [2, 2, 7]], [[2, 3, 4]], [[2, 3, 5], [2, 3, 6], [2, 3, 7], [2, 4, 5], [2, 4, 7]], [[2, 5, 5], [2, 5, 6], [2, 5, 7], [2, 6, 7], [2, 7, 7]], [[3, 3, 4]], [[3, 3, 5], [3, 3, 6], [3, 3, 7], [3, 4, 4], [3, 4, 5], [3, 4, 6], [3, 4, 7], [3, 5, 5]], [[3, 5, 6], [3, 5, 7], [3, 6, 6], [3, 6, 7], [3, 7, 7], [4, 4, 7], [4, 5, 6], [4, 5, 7]], [[4, 6, 7], [4, 7, 7], [5, 5, 6], [5, 5, 7], [5, 6, 6], [5, 6, 7], [5, 7, 7], [6, 6, 7]], [[6, 7, 7], [7, 7, 7]]]
def PriorityCube3_reps:List (List Nat):=PriorityCube3_blocks.flatten
def PriorityCube3_stab:List (List Nat):=[[0, 1, 2]]
theorem PriorityCube3_norm : stabCheck 3 [1, 2, 5] hitRows3 PriorityCube3_reps PriorityCube3_stab=true:=by decide
theorem PriorityCube3_cover (g:Graph) (hg:g∈cubePriorityBlock [1, 2, 5] PriorityCube3_reps)
    (ha:acceptKey ns333 (g.key ns333)=true):g.key ns333∈cubeSurvivorKeys:=by
  obtain ⟨Bs,hBs,hg⟩:=cubePriority_mem_blocks [1, 2, 5] PriorityCube3_reps PriorityCube3_blocks rfl g hg
  simp [PriorityCube3_blocks] at hBs
  rcases hBs with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18
  · subst Bs;exact PriorityCube3_b0_cover g hg ha
  · subst Bs;exact PriorityCube3_b1_cover g hg ha
  · subst Bs;exact PriorityCube3_b2_cover g hg ha
  · subst Bs;exact PriorityCube3_b3_cover g hg ha
  · subst Bs;exact PriorityCube3_b4_cover g hg ha
  · subst Bs;exact PriorityCube3_b5_cover g hg ha
  · subst Bs;exact PriorityCube3_b6_cover g hg ha
  · subst Bs;exact PriorityCube3_b7_cover g hg ha
  · subst Bs;exact PriorityCube3_b8_cover g hg ha
  · subst Bs;exact PriorityCube3_b9_cover g hg ha
  · subst Bs;exact PriorityCube3_b10_cover g hg ha
  · subst Bs;exact PriorityCube3_b11_cover g hg ha
  · subst Bs;exact PriorityCube3_b12_cover g hg ha
  · subst Bs;exact PriorityCube3_b13_cover g hg ha
  · subst Bs;exact PriorityCube3_b14_cover g hg ha
  · subst Bs;exact PriorityCube3_b15_cover g hg ha
  · subst Bs;exact PriorityCube3_b16_cover g hg ha
  · subst Bs;exact PriorityCube3_b17_cover g hg ha
  · subst Bs;exact PriorityCube3_b18_cover g hg ha
#print axioms PriorityCube3_norm
#print axioms PriorityCube3_cover
end M3Graph
