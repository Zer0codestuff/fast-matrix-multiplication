import TriangleSupportSets
import PointProjectionGeneral
import CriticalMaskSets

/-! Exact common-column native test family for target V's forward
critical product. Its rowplane is the annihilator of e1; all
coefficient evaluations outside the active Wplus bank and the
three old labels 8,9,10 vanish. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable def commonTopSupport:Finset TriangleSlots:=oldKnownSet {8,9,10} D.plusActiveW

theorem W_col2_line_of_plus_zero (i:Fin 10) (hi:i∉D.plusActiveW):
    (D.R.W i).col 2∈K∙(![0,1,0]:Vec3 K):=by
  have he:maskEval TPlus (D.R.W i)=0:=by simpa [plusActiveW] using hi
  have h0:D.R.W i 0 2=0:=by simpa [maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord] using congrFun he (0:Fin 2)
  have h2:D.R.W i 2 2=0:=by simpa [maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord] using congrFun he (1:Fin 2)
  refine Submodule.mem_span_singleton.mpr ⟨D.R.W i 1 2,?_⟩
  funext j;fin_cases j <;>simp [Matrix.col,h0,h2,Pi.smul_apply,smul_eq_mul]

theorem known_W_col2_line (i:Fin 11) (hi:i∉({8,9,10}:Finset (Fin 11))):
    (D.C.W i).col 2∈K∙(![0,1,0]:Vec3 K):=by
  refine Submodule.mem_span_singleton.mpr ⟨D.C.W i 1 2,?_⟩
  funext j
  fin_cases i <;>try exact False.elim (hi (by decide))
  all_goals fin_cases j <;>simp [Matrix.col,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Pi.smul_apply,smul_eq_mul]

theorem commonTop_native_supported:
    supported (D.C.extend D.R) D.commonTopSupport (commonColSlice (![0,0,1]:Vec3 K) rowPlane1):=by
  intro C hC i hi
  obtain ⟨r,hr,rfl⟩:=hC
  have hrow:r 1=0:=(rowPlane1_mem r).mp hr
  have hW:((D.C.extend D.R).W i).col 2∈K∙(![0,1,0]:Vec3 K):=by
    rcases i with j|j
    · exact D.known_W_col2_line j (fun h=>hi ((oldKnownSet_inl_iff _ _ _).mpr h))
    · exact D.W_col2_line_of_plus_zero j (fun h=>hi ((oldKnownSet_inr_iff _ _ _).mpr h))
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hW
  have hg:(D.C.extend D.R).gamma (dyad (![0,0,1]:Vec3 K) r) i=dotProduct r (((D.C.extend D.R).W i).col 2):=by
    simp [dyad,MatrixTape.gamma,Matrix.vecMulVec_apply,dotProduct,Matrix.col,Fin.sum_univ_succ]
  change (D.C.extend D.R).gamma (dyad (![0,0,1]:Vec3 K) r) i=0
  rw [hg,←hc,dotProduct_smul,dotProduct_comm r (![0,1,0]:Vec3 K),e1_dot,hrow,smul_zero]

end ExactTriangleChart
#print axioms rowPlane1_rank
#print axioms ExactTriangleChart.commonTop_native_supported
end M3TwoTriangle
