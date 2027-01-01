import BMixedFlattenDefPack


/- SOURCE R09MixedFlattenUA.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
def mixedFlatUAF (q r:K):Matrix (Fin 6) (Fin 4) K:=
  !![0,0,-q,0;
  0,0,q,q*r;
  0,0,-q,-q*r;
  1,0,0,0;
  -1,-r,-r,r-r^2;
  0,1,0,0]
def mixedFlatUAG0 (q r:K):Matrix (Fin 4) (Fin 12) K:=
  !![0,0,0,0,1,-1,0,0,0,0,-1,1;
  0,1,-1,0,0,0,0,-r,r,0,-1,1;
  0,0,0,0,0,0,0,0,0,0,1,-1;
  0,0,0,0,0,0,0,1,-1,0,0,0]
def mixedFlatUAG (q r:K):Matrix (Fin 4) (Fin 2×Fin 6) K:=fun i ac=>mixedFlatUAG0 q r i ⟨6*ac.1.val+ac.2.val,by omega⟩
set_option maxHeartbeats 0 in
theorem mixedFlatUA_factor (q r:K) (hq:q≠0) (hr:r≠0):mixedUFlattenA q r=mixedFlatUAF q r*mixedFlatUAG q r:=by
  ext i ac
  rcases ac with ⟨a,c⟩
  fin_cases i <;>fin_cases a <;>fin_cases c <;>simp [mixedUFlattenA,stackSlice,mixedSliceA,mixedMatrixA,zeroMatrix,e6,mixedFlatUAF,mixedFlatUAG,mixedFlatUAG0,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring

theorem mixedFlatUA_upper (q r:K) (hq:q≠0) (hr:r≠0):(mixedUFlattenA q r).rank≤4:=by
  rw [mixedFlatUA_factor q r hq hr]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (mixedFlatUAF q r))
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedFlatUA_upper
