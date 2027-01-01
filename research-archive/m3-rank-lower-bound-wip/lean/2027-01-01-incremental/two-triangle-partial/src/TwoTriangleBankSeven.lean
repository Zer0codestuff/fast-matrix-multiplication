import TwoTriangleBankRankLower

/-! The seven retained physical coordinates give an exact literal
matrix subspace. The old two station tests on each bank vanish at
every residual label, and the independent native double projection
gives equality, hence relation-code dimension exactly three. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def readSeven (M:Mat3 K):Fin 7→K:=![M 0 1,M 0 2,M 1 0,M 1 2,M 2 0,M 2 1,M 2 2]

def embedSeven : (Fin 7→K)→ₗ[K]Mat3 K where
  toFun v:=!![-v 2,v 0,v 1;v 2,0,v 3;v 4,v 5,v 6]
  map_add' v w:=by ext i j;fin_cases i <;>fin_cases j <;>simp [Matrix.add_apply] <;>ring
  map_smul' c v:=by ext i j;fin_cases i <;>fin_cases j <;>
    simp [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] <;>ring

def ESeven:Submodule K (Mat3 K):=embedSeven.range

theorem read_embedSeven (v:Fin 7→K):readSeven (embedSeven v)=v:=by
  funext j;fin_cases j <;>rfl

theorem embedSeven_rank:Module.finrank K (ESeven (K:=K))=7:=by
  have hi:Function.Injective (embedSeven (K:=K)):=by
    intro x y he
    simpa only [read_embedSeven] using congrArg readSeven he
  rw [ESeven,LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem embedSeven_constraints (M:Mat3 K) (h0:M 0 0=-M 1 0) (h1:M 1 1=0):
    M∈ESeven:=by
  refine ⟨readSeven M,?_⟩
  ext i j;fin_cases i <;>fin_cases j <;>simp [embedSeven,readSeven,h0,h1]

theorem normalA_trace0 (M:Mat3 K):Matrix.trace (normalA 0*M)=M 0 0+M 1 0:=by
  simp [normalA,dyad,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]
theorem normalA_trace1 (M:Mat3 K):Matrix.trace (normalA 1*M)=M 1 1:=by
  simp [normalA,dyad,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]

theorem not_station_slice_coeff_zero (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) TriangleSlots)
    (C:Mat3 K) (g:Fin 3→Fin 11) (hC:activeSlice T C=stationSet g) (i:Fin 10):
    T.gamma C (Sum.inr i)=0:=by
  classical
  by_contra hn
  have hm:Sum.inr i∈activeSlice T C:=by simp [activeSlice,hn]
  rw [hC] at hm
  exact stationSet_inr g i hm

namespace ExactTriangleChart
variable {K:Type*} [Field K] (D:ExactTriangleChart K)

theorem residual_U_constraints (i:Fin 10):D.R.U i 0 0=-D.R.U i 1 0∧D.R.U i 1 1=0:=by
  have h0:=not_station_slice_coeff_zero (D.C.extend D.R).rotate _ _ (D.A_support 0) i
  have h1:=not_station_slice_coeff_zero (D.C.extend D.R).rotate _ _ (D.A_support 1) i
  change Matrix.trace (normalA 0*D.R.U i)=0 at h0
  change Matrix.trace (normalA 1*D.R.U i)=0 at h1
  rw [normalA_trace0] at h0;rw [normalA_trace1] at h1
  refine ⟨?_,h1⟩
  linear_combination h0

theorem residual_V_constraints (i:Fin 10):D.R.V i 0 0=-D.R.V i 1 0∧D.R.V i 1 1=0:=by
  have h0:=not_station_slice_coeff_zero (D.C.extend D.R).rotate.rotate _ _ (D.B_support 1) i
  have h1:=not_station_slice_coeff_zero (D.C.extend D.R).rotate.rotate _ _ (D.B_support 0) i
  change Matrix.trace (normalA 0*D.R.V i)=0 at h0
  change Matrix.trace (normalA 1*D.R.V i)=0 at h1
  rw [normalA_trace0] at h0;rw [normalA_trace1] at h1
  refine ⟨?_,h1⟩
  linear_combination h0

theorem residual_W_constraints (i:Fin 10):D.R.W i 0 0=-D.R.W i 1 0∧D.R.W i 1 1=0:=by
  have h0:=not_station_slice_coeff_zero (D.C.extend D.R) _ _ (D.C_support 1) i
  have h1:=not_station_slice_coeff_zero (D.C.extend D.R) _ _ (D.C_support 0) i
  change Matrix.trace (normalA 0*D.R.W i)=0 at h0
  change Matrix.trace (normalA 1*D.R.W i)=0 at h1
  rw [normalA_trace0] at h0;rw [normalA_trace1] at h1
  refine ⟨?_,h1⟩
  linear_combination h0

theorem bankSpan_seven (v:Fin 10→Mat3 K)
    (hlo:7≤Module.finrank K (bankSpan v))
    (hcons:∀i,v i 0 0=-v i 1 0∧v i 1 1=0):bankSpan v=ESeven:=by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    exact embedSeven_constraints _ (hcons i).1 (hcons i).2
  · rw [embedSeven_rank];exact hlo

theorem residual_U_span:bankSpan D.R.U=ESeven:=
  bankSpan_seven _ D.residual_U_rank_lower D.residual_U_constraints
theorem residual_V_span:bankSpan D.R.V=ESeven:=
  bankSpan_seven _ D.residual_V_rank_lower D.residual_V_constraints
theorem residual_W_span:bankSpan D.R.W=ESeven:=
  bankSpan_seven _ D.residual_W_rank_lower D.residual_W_constraints

end ExactTriangleChart

def relationSpace (v:Fin 10→Mat3 K):Submodule K (Fin 10→K):=(bankMap (K:=K) v).ker

theorem relationSpace_rank (v:Fin 10→Mat3 K) (hv:bankSpan v=ESeven):
    Module.finrank K (relationSpace v)=3:=by
  have h:=LinearMap.finrank_range_add_finrank_ker (bankMap (K:=K) v)
  rw [bankMap_range,show Submodule.span K (Set.range v)=bankSpan v from rfl,hv,embedSeven_rank,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  change Module.finrank K (bankMap (K:=K) v).ker=3
  omega

theorem relationSpace_iff (v:Fin 10→Mat3 K) (d:Fin 10→K):
    d∈relationSpace v↔M3Foundation.TwoTriangle.LiteralRelation v d:=by
  rw [relationSpace,LinearMap.mem_ker]
  change (∑ i:Fin 10,d i • v i)=0↔_
  constructor
  · intro h p q
    simpa [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun h p) q
  · intro h
    ext p q
    simpa [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using h p q

namespace ExactTriangleChart
variable {K:Type*} [Field K] (D:ExactTriangleChart K)
theorem relation_U_rank:Module.finrank K (relationSpace D.R.U)=3:=relationSpace_rank _ D.residual_U_span
theorem relation_V_rank:Module.finrank K (relationSpace D.R.V)=3:=relationSpace_rank _ D.residual_V_span
theorem relation_W_rank:Module.finrank K (relationSpace D.R.W)=3:=relationSpace_rank _ D.residual_W_span
end ExactTriangleChart

#print axioms ExactTriangleChart.residual_U_span
#print axioms ExactTriangleChart.residual_V_span
#print axioms ExactTriangleChart.residual_W_span
#print axioms ExactTriangleChart.relation_U_rank
#print axioms relationSpace_iff
end M3TwoTriangle
