import TwoTriangleProductCodes
import CNoConicProof07
import RankOneSupportSix

/-! Independent physical coordinate planes and literal activity
sets, shared by common-top, common-star and fixed-ratio arguments.
No projected-native theorem is imported. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar

def rowPlane1:Submodule K (Vec3 K):=(dotLin (![0,1,0]:Vec3 K)).ker

theorem rowPlane1_mem (r:Vec3 K):r∈rowPlane1↔r 1=0:=by
  change dotProduct (![0,1,0]:Vec3 K) r=0↔_
  rw [e1_dot]

theorem rowPlane1_rank:Module.finrank K (rowPlane1 (K:=K))=2:=by
  have he:(![0,1,0]:Vec3 K)≠0:=by intro he;have hh:=congrFun he (1:Fin 3);simpa using hh
  have hn:dotLin (![0,1,0]:Vec3 K)≠0:=by
    intro hz
    have he:=LinearMap.congr_fun hz (![0,1,0]:Vec3 K)
    change dotProduct (![0,1,0]:Vec3 K) ![0,1,0]=0 at he
    rw [e1_dot] at he
    exact one_ne_zero he
  have hr:=nonzeroForm_ker_finrank (dotLin (![0,1,0]:Vec3 K)) hn
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
  change Module.finrank K (rowPlane1 (K:=K))+1=3 at hr
  omega

theorem e2_ne_vec:(![0,0,1]:Vec3 K)≠0:=by intro he;have hh:=congrFun he (2:Fin 3);simpa using hh

def rowPlane2:Submodule K (Vec3 K):=(dotLin (![0,0,1]:Vec3 K)).ker

theorem rowPlane2_mem (r:Vec3 K):r∈rowPlane2↔r 2=0:=by
  change dotProduct (![0,0,1]:Vec3 K) r=0↔_
  rw [e2_dot]

theorem rowPlane2_rank:Module.finrank K (rowPlane2 (K:=K))=2:=by
  have hn:dotLin (![0,0,1]:Vec3 K)≠0:=by
    intro hz
    have he:=LinearMap.congr_fun hz (![0,0,1]:Vec3 K)
    change dotProduct (![0,0,1]:Vec3 K) ![0,0,1]=0 at he
    rw [e2_dot] at he
    exact one_ne_zero he
  have hr:=nonzeroForm_ker_finrank (dotLin (![0,0,1]:Vec3 K)) hn
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
  change Module.finrank K (rowPlane2 (K:=K))+1=3 at hr
  omega

theorem e1_ne_vec:(![0,1,0]:Vec3 K)≠0:=by intro he;have hh:=congrFun he (1:Fin 3);simpa using hh

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable def fwdZeroU:Finset (Fin 10):=by
  classical
  exact Finset.univ.filter fun i=>maskEval (TFwd (D.C.x 5)) (D.R.U i)=0

noncomputable def plusZeroW:Finset (Fin 10):=by
  classical
  exact Finset.univ.filter fun i=>maskEval TPlus (D.R.W i)=0

noncomputable def plusActiveW:Finset (Fin 10):=by
  classical
  exact Finset.univ.filter fun i=>maskEval TPlus (D.R.W i)≠0


end ExactTriangleChart

#print axioms rowPlane1_rank
#print axioms rowPlane2_rank
#print axioms e2_ne_vec
end M3TwoTriangle
