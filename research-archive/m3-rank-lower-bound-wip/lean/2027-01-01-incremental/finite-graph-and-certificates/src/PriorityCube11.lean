import CubePreferredEarly
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def PriorityCube11_b0_W:List FastCubeEntry := []
theorem PriorityCube11_b0_cover : ∀g∈cubePriorityBlock [3, 3, 5] [[1, 1, 6], [1, 1, 7], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 3, 4], [1, 3, 5]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [3, 3, 5] [[1, 1, 6], [1, 1, 7], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 3, 4], [1, 3, 5]] PriorityCube11_b0_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube11_b1_W:List FastCubeEntry := []
theorem PriorityCube11_b1_cover : ∀g∈cubePriorityBlock [3, 3, 5] [[1, 3, 6], [1, 3, 7], [1, 4, 6], [1, 4, 7], [1, 5, 6], [1, 5, 7], [1, 6, 6], [1, 6, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [3, 3, 5] [[1, 3, 6], [1, 3, 7], [1, 4, 6], [1, 4, 7], [1, 5, 6], [1, 5, 7], [1, 6, 6], [1, 6, 7]] PriorityCube11_b1_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube11_b2_W:List FastCubeEntry := []
theorem PriorityCube11_b2_cover : ∀g∈cubePriorityBlock [3, 3, 5] [[1, 7, 7], [2, 2, 5], [2, 2, 7], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 3, 7], [2, 4, 5]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [3, 3, 5] [[1, 7, 7], [2, 2, 5], [2, 2, 7], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 3, 7], [2, 4, 5]] PriorityCube11_b2_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube11_b3_W:List FastCubeEntry := []
theorem PriorityCube11_b3_cover : ∀g∈cubePriorityBlock [3, 3, 5] [[2, 4, 7], [2, 5, 5], [2, 5, 6], [2, 5, 7], [2, 6, 7], [2, 7, 7], [3, 3, 4], [3, 3, 5]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [3, 3, 5] [[2, 4, 7], [2, 5, 5], [2, 5, 6], [2, 5, 7], [2, 6, 7], [2, 7, 7], [3, 3, 4], [3, 3, 5]] PriorityCube11_b3_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube11_b4_W:List FastCubeEntry := []
theorem PriorityCube11_b4_cover : ∀g∈cubePriorityBlock [3, 3, 5] [[3, 3, 6], [3, 3, 7], [3, 4, 4], [3, 4, 5], [3, 4, 6], [3, 4, 7], [3, 5, 5], [3, 5, 6]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [3, 3, 5] [[3, 3, 6], [3, 3, 7], [3, 4, 4], [3, 4, 5], [3, 4, 6], [3, 4, 7], [3, 5, 5], [3, 5, 6]] PriorityCube11_b4_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube11_b5_W:List FastCubeEntry := []
theorem PriorityCube11_b5_cover : ∀g∈cubePriorityBlock [3, 3, 5] [[3, 5, 7], [3, 6, 6], [3, 6, 7], [3, 7, 7], [4, 4, 7], [4, 5, 6], [4, 5, 7], [4, 6, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [3, 3, 5] [[3, 5, 7], [3, 6, 6], [3, 6, 7], [3, 7, 7], [4, 4, 7], [4, 5, 6], [4, 5, 7], [4, 6, 7]] PriorityCube11_b5_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube11_b6_W:List FastCubeEntry := []
theorem PriorityCube11_b6_cover : ∀g∈cubePriorityBlock [3, 3, 5] [[4, 7, 7], [5, 5, 6], [5, 5, 7], [5, 6, 6], [5, 6, 7], [5, 7, 7], [6, 6, 7], [6, 7, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [3, 3, 5] [[4, 7, 7], [5, 5, 6], [5, 5, 7], [5, 6, 6], [5, 6, 7], [5, 7, 7], [6, 6, 7], [6, 7, 7]] PriorityCube11_b6_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube11_b7_W:List FastCubeEntry := []
theorem PriorityCube11_b7_cover : ∀g∈cubePriorityBlock [3, 3, 5] [[7, 7, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [3, 3, 5] [[7, 7, 7]] PriorityCube11_b7_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube11_blocks:List (List (List Nat)):=[[[1, 1, 6], [1, 1, 7], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 3, 4], [1, 3, 5]], [[1, 3, 6], [1, 3, 7], [1, 4, 6], [1, 4, 7], [1, 5, 6], [1, 5, 7], [1, 6, 6], [1, 6, 7]], [[1, 7, 7], [2, 2, 5], [2, 2, 7], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 3, 7], [2, 4, 5]], [[2, 4, 7], [2, 5, 5], [2, 5, 6], [2, 5, 7], [2, 6, 7], [2, 7, 7], [3, 3, 4], [3, 3, 5]], [[3, 3, 6], [3, 3, 7], [3, 4, 4], [3, 4, 5], [3, 4, 6], [3, 4, 7], [3, 5, 5], [3, 5, 6]], [[3, 5, 7], [3, 6, 6], [3, 6, 7], [3, 7, 7], [4, 4, 7], [4, 5, 6], [4, 5, 7], [4, 6, 7]], [[4, 7, 7], [5, 5, 6], [5, 5, 7], [5, 6, 6], [5, 6, 7], [5, 7, 7], [6, 6, 7], [6, 7, 7]], [[7, 7, 7]]]
def PriorityCube11_reps:List (List Nat):=PriorityCube11_blocks.flatten
def PriorityCube11_stab:List (List Nat):=[[0, 1, 2]]
theorem PriorityCube11_norm : stabCheck 3 [3, 3, 5] hitRows3 PriorityCube11_reps PriorityCube11_stab=true:=by decide
theorem PriorityCube11_cover (g:Graph) (hg:g∈cubePriorityBlock [3, 3, 5] PriorityCube11_reps)
    (ha:acceptKey ns333 (g.key ns333)=true):g.key ns333∈cubeSurvivorKeys:=by
  obtain ⟨Bs,hBs,hg⟩:=cubePriority_mem_blocks [3, 3, 5] PriorityCube11_reps PriorityCube11_blocks rfl g hg
  simp [PriorityCube11_blocks] at hBs
  rcases hBs with h0|h1|h2|h3|h4|h5|h6|h7
  · subst Bs;exact PriorityCube11_b0_cover g hg ha
  · subst Bs;exact PriorityCube11_b1_cover g hg ha
  · subst Bs;exact PriorityCube11_b2_cover g hg ha
  · subst Bs;exact PriorityCube11_b3_cover g hg ha
  · subst Bs;exact PriorityCube11_b4_cover g hg ha
  · subst Bs;exact PriorityCube11_b5_cover g hg ha
  · subst Bs;exact PriorityCube11_b6_cover g hg ha
  · subst Bs;exact PriorityCube11_b7_cover g hg ha
#print axioms PriorityCube11_norm
#print axioms PriorityCube11_cover
end M3Graph
