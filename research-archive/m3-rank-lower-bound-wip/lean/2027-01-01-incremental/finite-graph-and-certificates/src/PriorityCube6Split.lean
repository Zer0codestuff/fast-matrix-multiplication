import PriorityCube6Part0
import PriorityCube6Part1
import PriorityCube6Part2
import PriorityCube6Part3
import PriorityCube6Part4
import PriorityCube6Part5
import PriorityCube6Part6
import PriorityCube6Part7
import CubePreferredEarly
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def PriorityCube6_blocks:List (List (List Nat)):=[[[1, 1, 6], [1, 1, 7]], [[1, 2, 4]], [[1, 2, 5]], [[1, 2, 6]], [[1, 2, 7]], [[1, 3, 4]], [[1, 3, 5], [1, 3, 6], [1, 3, 7]], [[1, 4, 6]], [[1, 4, 7]], [[1, 5, 6]], [[1, 5, 7], [1, 6, 6], [1, 6, 7], [1, 7, 7], [2, 2, 5], [2, 2, 7]], [[2, 3, 4]], [[2, 3, 5], [2, 3, 6], [2, 3, 7]], [[2, 4, 5]], [[2, 4, 7]], [[2, 5, 5]], [[2, 5, 6]], [[2, 5, 7], [2, 6, 7], [2, 7, 7], [3, 3, 4], [3, 3, 5], [3, 3, 6], [3, 3, 7], [3, 4, 4]], [[3, 4, 5]], [[3, 4, 6], [3, 4, 7], [3, 5, 5]], [[3, 5, 6], [3, 5, 7], [3, 6, 6], [3, 6, 7], [3, 7, 7], [4, 4, 7], [4, 5, 6], [4, 5, 7]], [[4, 6, 7], [4, 7, 7], [5, 5, 6], [5, 5, 7], [5, 6, 6], [5, 6, 7], [5, 7, 7], [6, 6, 7]], [[6, 7, 7], [7, 7, 7]]]
def PriorityCube6_reps:List (List Nat):=PriorityCube6_blocks.flatten
def PriorityCube6_stab:List (List Nat):=[[0, 1, 2]]
theorem PriorityCube6_norm : stabCheck 3 [1, 3, 6] hitRows3 PriorityCube6_reps PriorityCube6_stab=true:=by decide
theorem PriorityCube6_cover (g:Graph) (hg:g∈cubePriorityBlock [1, 3, 6] PriorityCube6_reps)
    (ha:acceptKey ns333 (g.key ns333)=true):g.key ns333∈cubeSurvivorKeys:=by
  obtain ⟨Bs,hBs,hg⟩:=cubePriority_mem_blocks [1, 3, 6] PriorityCube6_reps PriorityCube6_blocks rfl g hg
  simp [PriorityCube6_blocks] at hBs
  rcases hBs with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22
  · subst Bs;exact PriorityCube6_b0_cover g hg ha
  · subst Bs;exact PriorityCube6_b1_cover g hg ha
  · subst Bs;exact PriorityCube6_b2_cover g hg ha
  · subst Bs;exact PriorityCube6_b3_cover g hg ha
  · subst Bs;exact PriorityCube6_b4_cover g hg ha
  · subst Bs;exact PriorityCube6_b5_cover g hg ha
  · subst Bs;exact PriorityCube6_b6_cover g hg ha
  · subst Bs;exact PriorityCube6_b7_cover g hg ha
  · subst Bs;exact PriorityCube6_b8_cover g hg ha
  · subst Bs;exact PriorityCube6_b9_cover g hg ha
  · subst Bs;exact PriorityCube6_b10_cover g hg ha
  · subst Bs;exact PriorityCube6_b11_cover g hg ha
  · subst Bs;exact PriorityCube6_b12_cover g hg ha
  · subst Bs;exact PriorityCube6_b13_cover g hg ha
  · subst Bs;exact PriorityCube6_b14_cover g hg ha
  · subst Bs;exact PriorityCube6_b15_cover g hg ha
  · subst Bs;exact PriorityCube6_b16_cover g hg ha
  · subst Bs;exact PriorityCube6_b17_cover g hg ha
  · subst Bs;exact PriorityCube6_b18_cover g hg ha
  · subst Bs;exact PriorityCube6_b19_cover g hg ha
  · subst Bs;exact PriorityCube6_b20_cover g hg ha
  · subst Bs;exact PriorityCube6_b21_cover g hg ha
  · subst Bs;exact PriorityCube6_b22_cover g hg ha
#print axioms PriorityCube6_norm
#print axioms PriorityCube6_cover
end M3Graph
