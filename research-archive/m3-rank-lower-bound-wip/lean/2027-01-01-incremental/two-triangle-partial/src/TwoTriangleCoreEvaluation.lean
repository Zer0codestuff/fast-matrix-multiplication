import TwoTriangleProductCodes

/-! Weighted contraction of the already verified exact five-coordinate
core. The scalar projection and native 2×2 projection are merely
coordinate linear maps, so the calculation is characteristic-free. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "CR" => M3Foundation.TwoTriangle.coreRead
local notation "CT" => M3Foundation.TwoTriangle.coreTarget
local notation "CH" => M3Foundation.TwoTriangle.hp
local notation "CE" => M3Foundation.TwoTriangle.pe
local notation "CA" => M3Foundation.TwoTriangle.sa
local notation "CB" => M3Foundation.TwoTriangle.sb
local notation "CC" => M3Foundation.TwoTriangle.sc
abbrev Vec5 (K:Type*) := Fin 5→K

def coreEval (x y z a b c:Vec5 K):K:=(dotProduct x a)*(dotProduct y b)*(dotProduct z c)

def coreTargetWeighted (x y z:Vec5 K):K:=
  -coreEval x y z CH CH CH-coreEval x y z CE CE CE+
  coreEval x y z CC CC CC+coreEval x y z CA CC CB+coreEval x y z CB CA CC+
  coreEval x y z CC CB CA-coreEval x y z CE CA CB-coreEval x y z CA CB CE-coreEval x y z CB CE CA

theorem coreEval_sum (x y z a b c:Vec5 K):
    coreEval x y z a b c=∑i:Fin 5,∑j:Fin 5,∑k:Fin 5,(x i*y j*z k)*(a i*b j*c k):=by
  unfold coreEval dotProduct
  calc
    _=∑i:Fin 5,(x i*a i)*(∑j:Fin 5,y j*b j)*(∑k:Fin 5,z k*c k):=by simp only [Finset.sum_mul]
    _=∑i:Fin 5,∑j:Fin 5,(x i*a i)*(y j*b j)*(∑k:Fin 5,z k*c k):=by
      apply Finset.sum_congr rfl
      intro i hi
      have hmid:(x i*a i)*(∑j:Fin 5,y j*b j)=∑j:Fin 5,(x i*a i)*(y j*b j):=by rw [Finset.mul_sum]
      rw [hmid,Finset.sum_mul]
    _=∑i:Fin 5,∑j:Fin 5,∑k:Fin 5,(x i*y j*z k)*(a i*b j*c k):=by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

theorem coreTargetWeighted_eq (x y z:Vec5 K):
    coreTargetWeighted x y z=∑i:Fin 5,∑j:Fin 5,∑k:Fin 5,(x i*y j*z k)*CT i j k:=by
  unfold coreTargetWeighted
  simp_rw [coreEval_sum]
  simp only [←Finset.sum_neg_distrib,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  congr 1;funext i
  congr 1;funext j
  congr 1;funext k
  unfold M3Foundation.TwoTriangle.coreTarget
  ring

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem core_coordinate_eq (i j k:Fin 5):
    (∑l:Fin 10,CR (D.R.U l) i*CR (D.R.V l) j*CR (D.R.W l) k)=CT i j k:=by
  have he:=M3Foundation.TwoTriangle.residual_core D.C D.R D.exact i j k
  simpa only [M3Foundation.TwoTriangle.ev_core] using he

theorem core_weighted_eq (x y z:Vec5 K):
    (∑l:Fin 10,coreEval x y z (CR (D.R.U l)) (CR (D.R.V l)) (CR (D.R.W l)))=coreTargetWeighted x y z:=by
  simp_rw [coreEval_sum]
  rw [Finset.sum_comm]
  rw [coreTargetWeighted_eq]
  congr 1;funext i
  rw [Finset.sum_comm]
  congr 1;funext j
  rw [Finset.sum_comm]
  congr 1;funext k
  rw [←Finset.mul_sum,D.core_coordinate_eq]

end ExactTriangleChart
#print axioms coreTargetWeighted_eq
#print axioms ExactTriangleChart.core_weighted_eq
end M3TwoTriangle
