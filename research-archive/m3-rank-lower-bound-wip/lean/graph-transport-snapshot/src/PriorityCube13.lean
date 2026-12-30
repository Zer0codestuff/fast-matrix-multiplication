import CubePreferredEarly
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def PriorityCube13_b0_W:List FastCubeEntry := []
theorem PriorityCube13_b0_cover : ∀g∈cubePriorityBlock [3, 5, 6] [[1, 1, 6], [1, 1, 7], [1, 2, 4], [1, 2, 5], [1, 2, 7], [1, 3, 5], [1, 3, 6], [1, 3, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [3, 5, 6] [[1, 1, 6], [1, 1, 7], [1, 2, 4], [1, 2, 5], [1, 2, 7], [1, 3, 5], [1, 3, 6], [1, 3, 7]] PriorityCube13_b0_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube13_b1_W:List FastCubeEntry := [FastCubeEntry.keep ⟨238,427,427⟩]
theorem PriorityCube13_b1_cover : ∀g∈cubePriorityBlock [3, 5, 6] [[1, 6, 6], [1, 6, 7], [1, 7, 7], [3, 3, 5], [3, 3, 7], [3, 5, 6], [3, 5, 7], [3, 7, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [3, 5, 6] [[1, 6, 6], [1, 6, 7], [1, 7, 7], [3, 3, 5], [3, 3, 7], [3, 5, 6], [3, 5, 7], [3, 7, 7]] PriorityCube13_b1_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube13_b2_W:List FastCubeEntry := []
theorem PriorityCube13_b2_cover : ∀g∈cubePriorityBlock [3, 5, 6] [[7, 7, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [3, 5, 6] [[7, 7, 7]] PriorityCube13_b2_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube13_blocks:List (List (List Nat)):=[[[1, 1, 6], [1, 1, 7], [1, 2, 4], [1, 2, 5], [1, 2, 7], [1, 3, 5], [1, 3, 6], [1, 3, 7]], [[1, 6, 6], [1, 6, 7], [1, 7, 7], [3, 3, 5], [3, 3, 7], [3, 5, 6], [3, 5, 7], [3, 7, 7]], [[7, 7, 7]]]
def PriorityCube13_reps:List (List Nat):=PriorityCube13_blocks.flatten
def PriorityCube13_stab:List (List Nat):=[[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]
theorem PriorityCube13_norm : stabCheck 3 [3, 5, 6] hitRows3 PriorityCube13_reps PriorityCube13_stab=true:=by decide
theorem PriorityCube13_cover (g:Graph) (hg:g∈cubePriorityBlock [3, 5, 6] PriorityCube13_reps)
    (ha:acceptKey ns333 (g.key ns333)=true):g.key ns333∈cubeSurvivorKeys:=by
  obtain ⟨Bs,hBs,hg⟩:=cubePriority_mem_blocks [3, 5, 6] PriorityCube13_reps PriorityCube13_blocks rfl g hg
  simp [PriorityCube13_blocks] at hBs
  rcases hBs with h0|h1|h2
  · subst Bs;exact PriorityCube13_b0_cover g hg ha
  · subst Bs;exact PriorityCube13_b1_cover g hg ha
  · subst Bs;exact PriorityCube13_b2_cover g hg ha
#print axioms PriorityCube13_norm
#print axioms PriorityCube13_cover
end M3Graph
