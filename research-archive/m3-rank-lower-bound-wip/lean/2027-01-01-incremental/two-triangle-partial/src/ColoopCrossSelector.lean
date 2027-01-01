import ColoopBothUnitPlane7
import PlaneSelectorDirection

/-! Native exact-seven dual selector at old solo9. Its literal
column is fixed by the isolated native product. The residual word
must be nonzero at the original coloop, forcing an adjacent U
coloop without a rank-three product premise. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def UColoop (i:Fin 10):Prop:=∀d∈relationSpace D.R.U,d i=0

theorem alpha_kernel_last_row (A:Mat3 K) (h:∀j:Fin 10,D.R.alpha A j=0):A.row 2=0:=by
  classical
  have hle:ESeven≤(tracePairLin A).ker:=by
    rw [←D.residual_U_span]
    apply Submodule.span_le.mpr
    rintro M ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (h j)
  funext q
  have hm:dyad (basisE q) (![0,0,1]:Vec3 K)∈ESeven:=by
    apply embedSeven_constraints
    all_goals simp [dyad,Matrix.vecMulVec_apply]
  have he:=LinearMap.mem_ker.mp (hle hm)
  change Matrix.trace (A*dyad (basisE q) (![0,0,1]:Vec3 K))=0 at he
  fin_cases q <;>simpa [Matrix.trace,Matrix.mul_apply,Matrix.row,Fin.sum_univ_succ,basisE,dyad,Matrix.vecMulVec_apply] using he

theorem alpha_kernel_last_col (A:Mat3 K) (h:∀j:Fin 10,D.R.alpha A j=0):A.col 2=0:=by
  classical
  have hle:ESeven≤(tracePairLin A).ker:=by
    rw [←D.residual_U_span]
    apply Submodule.span_le.mpr
    rintro M ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (h j)
  funext q
  have hm:dyad (![0,0,1]:Vec3 K) (basisE q)∈ESeven:=by
    apply embedSeven_constraints
    all_goals simp [dyad,Matrix.vecMulVec_apply]
  have he:=LinearMap.mem_ker.mp (hle hm)
  change Matrix.trace (A*dyad (![0,0,1]:Vec3 K) (basisE q))=0 at he
  rw [show dyad (![0,0,1]:Vec3 K) (basisE q)=Matrix.vecMulVec ![0,0,1] (basisE q) from rfl,Matrix.mul_vecMulVec] at he
  fin_cases q <;>simpa [Matrix.trace,Matrix.mulVec,dotProduct,Matrix.col,Fin.sum_univ_succ,basisE,Matrix.vecMulVec_apply] using he

theorem UColoop_of_single_alpha (i:Fin 10) (A:Mat3 K) (hn:D.R.alpha A i≠0)
    (hz:∀j:Fin 10,j≠i→D.R.alpha A j=0):D.UColoop i:=by
  classical
  intro d hd
  have hm:D.R.rotate.rotate.betaLin A∈laneAnnihilator (relationSpace D.R.rotate.rotate.V):=
    betaLin_range_in_annihilator D.R.rotate.rotate ⟨A,rfl⟩
  have he:= (laneAnnihilator_iff _ _).mp hm d hd
  change (∑j:Fin 10,D.R.alpha A j*d j)=0 at he
  have hs:(∑j:Fin 10,D.R.alpha A j*d j)=D.R.alpha A i*d i:=by
    apply Finset.sum_eq_single i
    · intro j hj hji;rw [hz j hji,zero_mul]
    · simp
  rw [hs] at he
  exact (mul_eq_zero.mp he).resolve_left hn

theorem UColoop_transported (hmax:AtomBound6 (K:=K)) (i:Fin 10):
    ((D.cycleChart hmax).cycleChart hmax).VColoop i↔D.UColoop i:=Iff.rfl

namespace VColoopData
namespace BothUnitShape
variable {D} {i:Fin 10} {P:D.VColoopData i} (S:P.BothUnitShape)

def crossQ (_S:P.BothUnitShape):Vec3 K:=![-D.C.x 4,0,1]

theorem crossQ_ne:S.crossQ≠0:=by intro he;have hh:=congrFun he (2:Fin 3);simpa [crossQ] using hh

theorem primary_cross_selector (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    ∃p:Vec3 K,p≠0∧(D.C.extend D.R).alpha (dyad S.crossQ p) (Sum.inl 9)=1∧
      (∀j:Fin 10,j≠i→D.R.alpha (dyad S.crossQ p) j=0)∧D.R.alpha (dyad S.crossQ p) i≠0:=by
  classical
  let T:=D.C.extend D.R
  have h3:(activeSlice T (dyad (triColStd 1) (triRowStd 1))).card=3:=by
    change (activeSlice T (normalC 0)).card=3
    rw [D.C_support 0];decide
  have h9:Sum.inl (9:Fin 11)∈activeSlice T (dyad (triColStd 1) (triRowStd 1)):=by
    change Sum.inl (9:Fin 11)∈activeSlice T (normalC 0)
    rw [D.C_support 0];decide
  have hV:T.V (Sum.inl 9)=Matrix.vecMulVec S.crossQ (triRowStd 1):=by
    change D.C.V 9=Matrix.vecMulVec S.crossQ (triRowStd 1)
    rfl
  obtain ⟨p,hp,hα,hzero⟩:=M3Low223.exact_seven_selector_literal_col D.exact (by decide)
    (triColStd 1) (triRowStd 1) S.crossQ (triCol_ne 1) (triRow_ne 1) S.crossQ_ne h3
    S.primaryPlane S.primaryPlane_card (S.primaryPlane_wrow hx1 hr0)
    (fun j hj=>S.primaryPlane_outside_nonzero hx1 hr0 j (Finset.mem_sdiff.mp hj).2)
    (Sum.inl 9) h9 hV
  have hres:∀j:Fin 10,j≠i→D.R.alpha (dyad S.crossQ p) j=0:=by
    intro j hji
    exact hzero (Sum.inr j) (by simp [primaryPlane,oldKnownSet_inr_iff,hji]) (by simp)
  refine ⟨p,hp,hα,hres,?_⟩
  intro hi0
  have hall:∀j,D.R.alpha (dyad S.crossQ p) j=0:=by
    intro j;by_cases hj:j=i
    · rwa [hj]
    · exact hres _ hj
  have hr:=D.alpha_kernel_last_row (dyad S.crossQ p) hall
  apply hp
  funext j
  have he:=congrFun hr j
  simpa [Matrix.row,dyad,Matrix.vecMulVec_apply,crossQ] using he

include S in
theorem primary_cross_UColoop (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):D.UColoop i:=by
  obtain ⟨p,hp,ha,hzero,hi⟩:=S.primary_cross_selector hx1 hr0
  exact D.UColoop_of_single_alpha i (dyad S.crossQ p) hi hzero

end BothUnitShape
end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.alpha_kernel_last_row
#print axioms ExactTriangleChart.alpha_kernel_last_col
#print axioms ExactTriangleChart.UColoop_of_single_alpha
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.primary_cross_UColoop
end M3TwoTriangle
