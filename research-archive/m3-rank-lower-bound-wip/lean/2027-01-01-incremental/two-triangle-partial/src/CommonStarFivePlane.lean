import CommonStarFiveSupport
import PlaneFourAfterDeletion

/-! Exact four-dimensional native A test family that kills every
zero-forward residual factor and the three fixed old zero-bank labels.
The physical column aggregate is full iff its last shear is nonzero. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def fiveZeroA (x:K):(Fin 4→K)→ₗ[K]Mat3 K where
  toFun z:=!![z 0,z 1,0;z 2,z 3,0;x*z 2,0,0]
  map_add' a b:=by ext i j;fin_cases i <;>fin_cases j <;>simp [Matrix.add_apply,Pi.add_apply] <;>ring
  map_smul' t a:=by ext i j;fin_cases i <;>fin_cases j <;>simp [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] <;>ring

def fiveZeroPlane (x:K):Submodule K (Mat3 K):=(fiveZeroA x).range

theorem fiveZeroA_inj (x:K):Function.Injective (fiveZeroA x):=by
  classical
  intro u v he
  funext k
  fin_cases k
  · exact congrFun (congrFun he (0:Fin 3)) (0:Fin 3)
  · exact congrFun (congrFun he (0:Fin 3)) (1:Fin 3)
  · exact congrFun (congrFun he (1:Fin 3)) (0:Fin 3)
  · exact congrFun (congrFun he (1:Fin 3)) (1:Fin 3)

theorem fiveZeroPlane_rank (x:K):Module.finrank K (fiveZeroPlane x)=4:=by
  classical
  rw [fiveZeroPlane,LinearMap.finrank_range_of_inj (fiveZeroA_inj x),Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem fiveZeroPlane_row (x:K) (C:Mat3 K) (hC:C∈fiveZeroPlane x):leftApply (![0,0,1]:Vec3 K) C.transpose=0:=by
  classical
  obtain ⟨z,rfl⟩:=hC
  funext j
  fin_cases j <;>simp [leftApply_eq_vecMul,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.transpose_apply,fiveZeroA]

theorem fiveZeroPlane_col_zero (C:Mat3 K) (hC:C∈fiveZeroPlane (0:K)):leftApply (![0,0,1]:Vec3 K) C=0:=by
  classical
  obtain ⟨z,rfl⟩:=hC
  funext j
  fin_cases j <;>simp [leftApply_eq_vecMul,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,fiveZeroA]

theorem fiveZeroPlane_col_full (x:K) (hx:x≠0):Module.finrank K (colAggregate (fiveZeroPlane x))=3:=by
  classical
  let H:=colAggregate (fiveZeroPlane x)
  have he0:(![1,0,0]:Vec3 K)∈H:=by
    apply Submodule.subset_span
    refine ⟨fiveZeroA x ![1,0,0,0],⟨_,rfl⟩,0,?_⟩
    funext j;fin_cases j <;>simp [fiveZeroA]
  have he1:(![0,1,0]:Vec3 K)∈H:=by
    apply Submodule.subset_span
    refine ⟨fiveZeroA x ![0,0,0,1],⟨_,rfl⟩,1,?_⟩
    funext j;fin_cases j <;>simp [fiveZeroA]
  have he:(![0,1,x]:Vec3 K)∈H:=by
    apply Submodule.subset_span
    refine ⟨fiveZeroA x ![0,0,1,0],⟨_,rfl⟩,0,?_⟩
    funext j;fin_cases j <;>simp [fiveZeroA]
  have he2:(![0,0,1]:Vec3 K)∈H:=by
    have hh:=Submodule.smul_mem H x⁻¹ (Submodule.sub_mem H he he1)
    have eq: x⁻¹ • ((![0,1,x]:Vec3 K)-![0,1,0])=(![0,0,1]:Vec3 K):=by
      funext j;fin_cases j <;>simp [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hx]
    rwa [eq] at hh
  have htop:H=⊤:=by
    apply top_unique
    intro v hv
    have ee:v=v 0 • (![1,0,0]:Vec3 K)+v 1 • (![0,1,0]:Vec3 K)+v 2 • (![0,0,1]:Vec3 K):=by
      funext j;fin_cases j <;>simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [ee]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
      (Submodule.smul_mem _ _ he2)
  change Module.finrank K H=3
  rw [htop,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable def fiveZeroKnown:Finset (Fin 11):=by
  classical
  exact if D.C.x 2=0 then {0,1,2,3,4,5,6} else {0,1,2,3,4,5,6,7}

noncomputable def fiveZeroSupport:Finset TriangleSlots:=oldKnownSet D.fiveZeroKnown D.fwdActiveU

theorem fiveZero_residual_coeff_zero (z:Fin 4→K) (i:Fin 10) (hi:i∈D.fwdZeroU):
    (D.C.extend D.R).alpha (fiveZeroA (D.C.x 5) z) (Sum.inr i)=0:=by
  classical
  have h0:maskEval (M3Foundation.TwoTriangle.forward (D.C.x 5)) (D.R.U i)=0:=(Finset.mem_filter.mp hi).2
  have hp:D.R.U i 1 0=0:=by simpa [maskEval,M3Foundation.TwoTriangle.forward] using congrFun h0 (0:Fin 2)
  have hq:D.R.U i 0 1+D.C.x 5*D.R.U i 0 2=0:=by
    simpa [maskEval,M3Foundation.TwoTriangle.forward,M3Foundation.TwoTriangle.ev_add,M3Foundation.TwoTriangle.ev_smul,
      M3Foundation.TwoTriangle.ev_coord] using congrFun h0 (1:Fin 2)
  have hc:=D.residual_U_constraints i
  simp [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,M3Foundation.TwoTriangle.Chart.extend,fiveZeroA,hp,hc.1,hc.2,Fin.sum_univ_succ]
  linear_combination z 2*hq

theorem fiveZero_known_coeff_zero (z:Fin 4→K) (i:Fin 11) (hi:i∉D.fiveZeroKnown):
    (D.C.extend D.R).alpha (fiveZeroA (D.C.x 5) z) (Sum.inl i)=0:=by
  classical
  by_cases hx:D.C.x 2=0
  · fin_cases i <;>simp [fiveZeroKnown,hx] at hi
    all_goals simp [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,M3Foundation.TwoTriangle.Chart.extend,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,
      fiveZeroA,Fin.sum_univ_succ,hx] <;>ring
  · fin_cases i <;>simp [fiveZeroKnown,hx] at hi
    all_goals simp [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,M3Foundation.TwoTriangle.Chart.extend,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,
      fiveZeroA,Fin.sum_univ_succ,hx] <;>ring

theorem fiveZeroPlane_supported:supported (D.C.extend D.R).rotate D.fiveZeroSupport (fiveZeroPlane (D.C.x 5)):=by
  classical
  rintro A ⟨z,rfl⟩ i hi
  change (D.C.extend D.R).alpha (fiveZeroA (D.C.x 5) z) i=0
  rcases i with i|i
  · exact D.fiveZero_known_coeff_zero z i (fun he=>hi ((oldKnownSet_inl_iff _ _ _).mpr he))
  · apply D.fiveZero_residual_coeff_zero z i
    by_contra hn
    exact hi ((oldKnownSet_inr_iff _ _ _).mpr (by simp [fwdActiveU,hn]))

end ExactTriangleChart
#print axioms fiveZeroPlane_rank
#print axioms fiveZeroPlane_col_full
#print axioms ExactTriangleChart.fiveZeroPlane_supported
end M3TwoTriangle
