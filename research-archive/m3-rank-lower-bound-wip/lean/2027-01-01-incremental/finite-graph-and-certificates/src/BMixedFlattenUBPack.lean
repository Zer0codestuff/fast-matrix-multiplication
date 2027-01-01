import BMixedFlattenDefPack


/- SOURCE R09MixedFlattenUB.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
def mixedFlatUBF (q r:K):Matrix (Fin 6) (Fin 4) K:=
  !![-1,0,0,0;
  q,-q+1-r+q*r,-q+1-r,q;
  0,r,r,0;
  0,1,0,0;
  0,-1,-1,0;
  0,1,1,0]
def mixedFlatUBG0 (q r:K):Matrix (Fin 4) (Fin 12) K:=
  !![0,0,0,0,q*r,-r,0,0,0,0,-q,1;
  0,0,0,0,-q,1,0,0,0,0,0,0;
  0,-q,1,0,-1+q,0,0,q,0,0,0,0;
  0,-q+1,0,0,0,0,0,q-1,1,0,-1+q,0]
def mixedFlatUBG (q r:K):Matrix (Fin 4) (Fin 2×Fin 6) K:=fun i ac=>mixedFlatUBG0 q r i ⟨6*ac.1.val+ac.2.val,by omega⟩
set_option maxHeartbeats 0 in
theorem mixedFlatUB_factor (q r:K) (hq:q≠0) (hr:r≠0):mixedUFlattenB q r=mixedFlatUBF q r*mixedFlatUBG q r:=by
  ext i ac
  rcases ac with ⟨a,c⟩
  fin_cases i <;>fin_cases a <;>fin_cases c <;>simp [mixedUFlattenB,stackSlice,mixedSliceB,mixedMatrixB,zeroMatrix,e6,mixedFlatUBF,mixedFlatUBG,mixedFlatUBG0,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring

theorem mixedFlatUB_upper (q r:K) (hq:q≠0) (hr:r≠0):(mixedUFlattenB q r).rank≤4:=by
  rw [mixedFlatUB_factor q r hq hr]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (mixedFlatUBF q r))
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedFlatUB_upper
