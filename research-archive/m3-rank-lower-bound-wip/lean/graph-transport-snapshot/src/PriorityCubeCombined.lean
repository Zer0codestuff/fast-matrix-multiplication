import CubeLight
import CubePreferredEarly
import PriorityCube2
import PriorityCube3Split
import PriorityCube4Split
import PriorityCube5
import PriorityCube6Split
import CubeWeak7
import PriorityCube8
import PriorityCube9
import CubeWeak10
import PriorityCube11
import CubeWeak12
import PriorityCube13
import CubeWeak14
import CubeWeak15
import CubeWeak16
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem CubeOldNorm7:stabCheck 3 [1, 3, 7] hitRows3 hitRows3 [[0,1,2]]=true:=by decide
theorem CubeOldNorm10:stabCheck 3 [1, 7, 7] hitRows3 hitRows3 [[0,1,2]]=true:=by decide
theorem CubeOldNorm12:stabCheck 3 [3, 3, 7] hitRows3 hitRows3 [[0,1,2]]=true:=by decide
theorem CubeOldNorm14:stabCheck 3 [3, 5, 7] hitRows3 hitRows3 [[0,1,2]]=true:=by decide
theorem CubeOldNorm15:stabCheck 3 [3, 7, 7] hitRows3 hitRows3 [[0,1,2]]=true:=by decide
theorem CubeOldNorm16:stabCheck 3 [7, 7, 7] hitRows3 hitRows3 [[0,1,2]]=true:=by decide
theorem CubeOldNorm0:stabCheck 3 [1, 1, 6] hitRows3 hitRows3 [[0,1,2]]=true:=by decide
theorem CubeOldNorm1:stabCheck 3 [1, 1, 7] hitRows3 hitRows3 [[0,1,2]]=true:=by decide
theorem priorityCube_cover (A:List Nat) (hA:A∈canonRows3):∃reps stab:List (List Nat),
    stabCheck 3 A hitRows3 reps stab=true ∧ ∀g∈cubicAtA A,g∈cubePriorityBlock A reps→g.bounded ns333=true→
      acceptKey ns333 (g.key ns333)=true→Signal.matchOK Ops.bool ns333 (keyEdges ns333 g)=true→
      Signal.forcedEdge Ops.bool ns333 (keyEdges ns333 g)=true→g.key ns333∈orbitKeys ns333 old333:=by
  rw [canonRows3_exact] at hA
  simp at hA
  rcases hA with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16
  · subst A
    refine ⟨hitRows3,[[0,1,2]],CubeOldNorm0,?_⟩
    intro g hg _ hb ha hm hf
    have hh:=cube_no_match_A [1, 1, 6] g hg hb (by decide)
    rw [hh] at hm
    contradiction
  · subst A
    refine ⟨hitRows3,[[0,1,2]],CubeOldNorm1,?_⟩
    intro g hg _ hb ha hm hf
    have hh:=cube_no_match_A [1, 1, 7] g hg hb (by decide)
    rw [hh] at hm
    contradiction
  · subst A
    refine ⟨PriorityCube2_reps,PriorityCube2_stab,PriorityCube2_norm,?_⟩
    intro g hg hmem hb ha hm hf
    exact cubeSurvivorKeys_orbit _ (PriorityCube2_cover g hmem ha)
  · subst A
    refine ⟨PriorityCube3_reps,PriorityCube3_stab,PriorityCube3_norm,?_⟩
    intro g hg hmem hb ha hm hf
    exact cubeSurvivorKeys_orbit _ (PriorityCube3_cover g hmem ha)
  · subst A
    refine ⟨PriorityCube4_reps,PriorityCube4_stab,PriorityCube4_norm,?_⟩
    intro g hg hmem hb ha hm hf
    exact cubeSurvivorKeys_orbit _ (PriorityCube4_cover g hmem ha)
  · subst A
    refine ⟨PriorityCube5_reps,PriorityCube5_stab,PriorityCube5_norm,?_⟩
    intro g hg hmem hb ha hm hf
    exact cubeSurvivorKeys_orbit _ (PriorityCube5_cover g hmem ha)
  · subst A
    refine ⟨PriorityCube6_reps,PriorityCube6_stab,PriorityCube6_norm,?_⟩
    intro g hg hmem hb ha hm hf
    exact cubeSurvivorKeys_orbit _ (PriorityCube6_cover g hmem ha)
  · subst A
    refine ⟨hitRows3,[[0,1,2]],CubeOldNorm7,?_⟩
    intro g hg _ hb ha hm hf
    have hv:CubeWeak7_W.all (fun w=>w.atom.light)=true:=by decide
    have hk:=cubic_weak_light_cover [1, 3, 7] CubeWeak7_keys CubeWeak7_R CubeWeak7_keys_eq CubeWeak7_W (List.all_eq_true.mp hv) CubeWeak7_mask g hg ha hm hf
    simp [CubeWeak7_R] at hk
    rw [hk];exact cubicOrbit0
  · subst A
    refine ⟨PriorityCube8_reps,PriorityCube8_stab,PriorityCube8_norm,?_⟩
    intro g hg hmem hb ha hm hf
    exact cubeSurvivorKeys_orbit _ (PriorityCube8_cover g hmem ha)
  · subst A
    refine ⟨PriorityCube9_reps,PriorityCube9_stab,PriorityCube9_norm,?_⟩
    intro g hg hmem hb ha hm hf
    exact cubeSurvivorKeys_orbit _ (PriorityCube9_cover g hmem ha)
  · subst A
    refine ⟨hitRows3,[[0,1,2]],CubeOldNorm10,?_⟩
    intro g hg _ hb ha hm hf
    have hv:CubeWeak10_W.all (fun w=>w.atom.light)=true:=by decide
    have hk:=cubic_weak_light_cover [1, 7, 7] CubeWeak10_keys CubeWeak10_R CubeWeak10_keys_eq CubeWeak10_W (List.all_eq_true.mp hv) CubeWeak10_mask g hg ha hm hf
    simp [CubeWeak10_R] at hk
  · subst A
    refine ⟨PriorityCube11_reps,PriorityCube11_stab,PriorityCube11_norm,?_⟩
    intro g hg hmem hb ha hm hf
    exact cubeSurvivorKeys_orbit _ (PriorityCube11_cover g hmem ha)
  · subst A
    refine ⟨hitRows3,[[0,1,2]],CubeOldNorm12,?_⟩
    intro g hg _ hb ha hm hf
    have hv:CubeWeak12_W.all (fun w=>w.atom.light)=true:=by decide
    have hk:=cubic_weak_light_cover [3, 3, 7] CubeWeak12_keys CubeWeak12_R CubeWeak12_keys_eq CubeWeak12_W (List.all_eq_true.mp hv) CubeWeak12_mask g hg ha hm hf
    simp [CubeWeak12_R] at hk
  · subst A
    refine ⟨PriorityCube13_reps,PriorityCube13_stab,PriorityCube13_norm,?_⟩
    intro g hg hmem hb ha hm hf
    exact cubeSurvivorKeys_orbit _ (PriorityCube13_cover g hmem ha)
  · subst A
    refine ⟨hitRows3,[[0,1,2]],CubeOldNorm14,?_⟩
    intro g hg _ hb ha hm hf
    have hv:CubeWeak14_W.all (fun w=>w.atom.light)=true:=by decide
    have hk:=cubic_weak_light_cover [3, 5, 7] CubeWeak14_keys CubeWeak14_R CubeWeak14_keys_eq CubeWeak14_W (List.all_eq_true.mp hv) CubeWeak14_mask g hg ha hm hf
    simp [CubeWeak14_R] at hk
  · subst A
    refine ⟨hitRows3,[[0,1,2]],CubeOldNorm15,?_⟩
    intro g hg _ hb ha hm hf
    have hv:CubeWeak15_W.all (fun w=>w.atom.light)=true:=by decide
    have hk:=cubic_weak_light_cover [3, 7, 7] CubeWeak15_keys CubeWeak15_R CubeWeak15_keys_eq CubeWeak15_W (List.all_eq_true.mp hv) CubeWeak15_mask g hg ha hm hf
    simp [CubeWeak15_R] at hk
  · subst A
    refine ⟨hitRows3,[[0,1,2]],CubeOldNorm16,?_⟩
    intro g hg _ hb ha hm hf
    have hv:CubeWeak16_W.all (fun w=>w.atom.light)=true:=by decide
    have hk:=cubic_weak_light_cover [7, 7, 7] CubeWeak16_keys CubeWeak16_R CubeWeak16_keys_eq CubeWeak16_W (List.all_eq_true.mp hv) CubeWeak16_mask g hg ha hm hf
    simp [CubeWeak16_R] at hk
#print axioms priorityCube_cover
end M3Graph
