import BZeroTensorCorePack


/- SOURCE R09ZeroModelLin.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

set_option maxHeartbeats 0 in
def zeroSliceLM (p q r:K):(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K where
  toFun x:=zeroMatrix p q r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  map_add' x y:=by ext i j;fin_cases i <;>fin_cases j <;>simp [zeroMatrix,Pi.add_apply] <;>ring
  map_smul' lam x:=by ext i j;fin_cases i <;>fin_cases j <;>simp [zeroMatrix,Pi.smul_apply,smul_eq_mul] <;>ring

theorem zeroSliceLM_no_rank_one (p q r:K) (hp:p≠0) (hq:q≠0) (hr:r≠0) (x:Test6 K)
    (h:(zeroSliceLM p q r x).rank≤1):x=0:=by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=zeroRank_one_only_zero p q r _ _ _ _ _ _ hp hq hr h
  funext i;fin_cases i <;>simp [h0,h1,h2,h3,h4,h5]

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroSliceLM_no_rank_one
