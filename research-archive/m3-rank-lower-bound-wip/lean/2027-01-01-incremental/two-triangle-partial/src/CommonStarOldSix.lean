import CommonStarOldSixBase
/-! The two old C triple banks together are literal six-vector
bases of the native top-two physical banks. This exact coordinate
certificate proves the required independence after taking any
subset of old overlap labels. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

set_option maxHeartbeats 600000 in
theorem oldC_U_subset_independent (O:Finset TriangleSlots) (hO:O⊆oldCset):
    LinearIndependent K (fun i:{i//i∈O}=>((D.C.extend D.R).U i.val)):=by
  let v:TriangleSlots→Mat3 K:=(D.C.extend D.R).U
  have h:LinearIndependent K (fun j:Fin 6=>D.C.U (oldCindex j)):=oldC_U_independent D.C
  have he:(fun j:Fin 6=>v (oldCslot j))=(fun j:Fin 6=>D.C.U (oldCindex j)):=rfl
  have hli:LinearIndependent K (fun j:Fin 6=>v (oldCslot j)):=by rw [he];exact h
  exact oldC_subset_independent v hli O hO

set_option maxHeartbeats 600000 in
theorem oldC_V_subset_independent (O:Finset TriangleSlots) (hO:O⊆oldCset):
    LinearIndependent K (fun i:{i//i∈O}=>((D.C.extend D.R).V i.val)):=by
  let v:TriangleSlots→Mat3 K:=(D.C.extend D.R).V
  have h:LinearIndependent K (fun j:Fin 6=>D.C.V (oldCindex j)):=oldC_V_independent D.C
  have he:(fun j:Fin 6=>v (oldCslot j))=(fun j:Fin 6=>D.C.V (oldCindex j)):=rfl
  have hli:LinearIndependent K (fun j:Fin 6=>v (oldCslot j)):=by rw [he];exact h
  exact oldC_subset_independent v hli O hO

theorem oldC_U_row2_zero (i:TriangleSlots) (hi:i∈oldCset):((D.C.extend D.R).U i).row 2=0:=by
  classical
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
  funext k
  fin_cases j <;>fin_cases k <;>simp [oldCslot,oldCindex,M3Foundation.TwoTriangle.Chart.extend,
    M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
    M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,Matrix.row]

theorem oldC_V_col2_zero (i:TriangleSlots) (hi:i∈oldCset):((D.C.extend D.R).V i).col 2=0:=by
  classical
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
  funext k
  fin_cases j <;>fin_cases k <;>simp [oldCslot,oldCindex,M3Foundation.TwoTriangle.Chart.extend,
    M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
    M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,Matrix.col]

end ExactTriangleChart
#print axioms oldC_U_independent
#print axioms oldC_V_independent
#print axioms ExactTriangleChart.oldC_U_subset_independent
#print axioms ExactTriangleChart.oldC_V_subset_independent
end M3TwoTriangle
