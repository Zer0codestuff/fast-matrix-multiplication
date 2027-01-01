import CubePreferredEarly
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def PriorityCube8_b0_W:List FastCubeEntry := []
theorem PriorityCube8_b0_cover : ∀g∈cubePriorityBlock [1, 6, 6] [[1, 1, 6], [1, 1, 7], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 3, 5], [1, 3, 6]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [1, 6, 6] [[1, 1, 6], [1, 1, 7], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 3, 5], [1, 3, 6]] PriorityCube8_b0_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube8_b1_W:List FastCubeEntry := []
theorem PriorityCube8_b1_cover : ∀g∈cubePriorityBlock [1, 6, 6] [[1, 3, 7], [1, 6, 6], [1, 6, 7], [1, 7, 7], [2, 2, 5], [2, 2, 7], [2, 3, 4], [2, 3, 5]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [1, 6, 6] [[1, 3, 7], [1, 6, 6], [1, 6, 7], [1, 7, 7], [2, 2, 5], [2, 2, 7], [2, 3, 4], [2, 3, 5]] PriorityCube8_b1_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube8_b2_W:List FastCubeEntry := [FastCubeEntry.reject ⟨⟨362,362,433⟩,[(0, 1, 0), (1, 0, 1), (1, 2, 2), (2, 0, 1), (2, 2, 2), (5, 1, 2), (5, 2, 0), (0, 5, 5), (0, 5, 5), (1, 5, 5), (2, 5, 5), (5, 0, 5), (5, 1, 5), (5, 5, 0), (5, 5, 1)],Atom.shape⟩,FastCubeEntry.reject ⟨⟨283,362,433⟩,[(0, 1, 0), (1, 0, 1), (1, 1, 2), (2, 2, 2), (0, 0, 5), (5, 2, 0), (2, 5, 1), (0, 5, 5), (1, 5, 5), (2, 5, 5), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 5, 0), (5, 5, 1), (5, 5, 2)],Atom.plane 0 1 0⟩,FastCubeEntry.reject ⟨⟨227,362,433⟩,[(0, 1, 0), (1, 2, 2), (2, 0, 1), (2, 1, 2), (0, 0, 5), (5, 2, 0), (1, 5, 1), (0, 5, 5), (1, 5, 5), (2, 5, 5), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 5, 0), (5, 5, 1), (5, 5, 2)],Atom.plane 0 1 0⟩,FastCubeEntry.reject ⟨⟨220,362,433⟩,[(0, 2, 0), (1, 0, 1), (1, 1, 2), (2, 0, 1), (2, 1, 2), (5, 1, 0), (5, 2, 2), (0, 5, 5), (0, 5, 5), (1, 5, 5), (2, 5, 5), (5, 0, 5), (5, 2, 5), (5, 5, 0), (5, 5, 1)],Atom.shape⟩,FastCubeEntry.reject ⟨⟨341,362,433⟩,[(0, 2, 0), (1, 1, 2), (2, 0, 1), (2, 2, 2), (0, 0, 5), (5, 1, 0), (1, 5, 1), (0, 5, 5), (1, 5, 5), (2, 5, 5), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 5, 0), (5, 5, 1), (5, 5, 2)],Atom.plane 0 1 0⟩,FastCubeEntry.reject ⟨⟨173,362,433⟩,[(0, 2, 0), (1, 0, 1), (1, 2, 2), (2, 1, 2), (0, 0, 5), (5, 1, 0), (2, 5, 1), (0, 5, 5), (1, 5, 5), (2, 5, 5), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 5, 0), (5, 5, 1), (5, 5, 2)],Atom.plane 0 1 0⟩]
theorem PriorityCube8_b2_cover : ∀g∈cubePriorityBlock [1, 6, 6] [[2, 3, 6], [2, 3, 7], [2, 4, 7], [2, 5, 5], [2, 5, 6], [2, 5, 7], [2, 6, 7], [2, 7, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [1, 6, 6] [[2, 3, 6], [2, 3, 7], [2, 4, 7], [2, 5, 5], [2, 5, 6], [2, 5, 7], [2, 6, 7], [2, 7, 7]] PriorityCube8_b2_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube8_b3_W:List FastCubeEntry := []
theorem PriorityCube8_b3_cover : ∀g∈cubePriorityBlock [1, 6, 6] [[3, 3, 5], [3, 3, 6], [3, 3, 7], [3, 5, 6], [3, 5, 7], [3, 6, 6], [3, 6, 7], [3, 7, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [1, 6, 6] [[3, 3, 5], [3, 3, 6], [3, 3, 7], [3, 5, 6], [3, 5, 7], [3, 6, 6], [3, 6, 7], [3, 7, 7]] PriorityCube8_b3_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube8_b4_W:List FastCubeEntry := []
theorem PriorityCube8_b4_cover : ∀g∈cubePriorityBlock [1, 6, 6] [[6, 6, 7], [6, 7, 7], [7, 7, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [1, 6, 6] [[6, 6, 7], [6, 7, 7], [7, 7, 7]] PriorityCube8_b4_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube8_blocks:List (List (List Nat)):=[[[1, 1, 6], [1, 1, 7], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 3, 5], [1, 3, 6]], [[1, 3, 7], [1, 6, 6], [1, 6, 7], [1, 7, 7], [2, 2, 5], [2, 2, 7], [2, 3, 4], [2, 3, 5]], [[2, 3, 6], [2, 3, 7], [2, 4, 7], [2, 5, 5], [2, 5, 6], [2, 5, 7], [2, 6, 7], [2, 7, 7]], [[3, 3, 5], [3, 3, 6], [3, 3, 7], [3, 5, 6], [3, 5, 7], [3, 6, 6], [3, 6, 7], [3, 7, 7]], [[6, 6, 7], [6, 7, 7], [7, 7, 7]]]
def PriorityCube8_reps:List (List Nat):=PriorityCube8_blocks.flatten
def PriorityCube8_stab:List (List Nat):=[[0, 1, 2], [0, 2, 1]]
theorem PriorityCube8_norm : stabCheck 3 [1, 6, 6] hitRows3 PriorityCube8_reps PriorityCube8_stab=true:=by decide
theorem PriorityCube8_cover (g:Graph) (hg:g∈cubePriorityBlock [1, 6, 6] PriorityCube8_reps)
    (ha:acceptKey ns333 (g.key ns333)=true):g.key ns333∈cubeSurvivorKeys:=by
  obtain ⟨Bs,hBs,hg⟩:=cubePriority_mem_blocks [1, 6, 6] PriorityCube8_reps PriorityCube8_blocks rfl g hg
  simp [PriorityCube8_blocks] at hBs
  rcases hBs with h0|h1|h2|h3|h4
  · subst Bs;exact PriorityCube8_b0_cover g hg ha
  · subst Bs;exact PriorityCube8_b1_cover g hg ha
  · subst Bs;exact PriorityCube8_b2_cover g hg ha
  · subst Bs;exact PriorityCube8_b3_cover g hg ha
  · subst Bs;exact PriorityCube8_b4_cover g hg ha
#print axioms PriorityCube8_norm
#print axioms PriorityCube8_cover
end M3Graph
