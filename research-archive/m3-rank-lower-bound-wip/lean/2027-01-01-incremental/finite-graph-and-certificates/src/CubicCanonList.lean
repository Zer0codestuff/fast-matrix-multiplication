import CubicPruned
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem canonRows3_exact : canonRows3 = [[1,1,6],[1,1,7],[1,2,4],[1,2,5],[1,2,7],[1,3,5],[1,3,6],[1,3,7],[1,6,6],[1,6,7],[1,7,7],[3,3,5],[3,3,7],[3,5,6],[3,5,7],[3,7,7],[7,7,7]] := by
  rw [canonRows3_eq_fast] <;> decide
#print axioms canonRows3_exact
def cubeCanonCheck : Bool := hitRows3.all fun A =>
  (perms 3).any fun p => canonRows3.contains (permRows p A)
theorem cubeCanonCheck_exact : cubeCanonCheck=true := by
  unfold cubeCanonCheck
  rw [canonRows3_exact]
  simp only [permRows_eq_fast] <;> decide
theorem cubeCanon_normalize (A : List Nat) (hA:A∈hitRows3) :
    ∃ p, p.Perm (List.range 3) ∧ permRows p A∈canonRows3 := by
  rcases List.any_eq_true.mp (List.all_eq_true.mp cubeCanonCheck_exact A hA) with ⟨p,hp,hh⟩
  exact ⟨p,perms_sound 3 hp,List.contains_iff_mem.mp hh⟩
#print axioms cubeCanon_normalize
end M3Graph
