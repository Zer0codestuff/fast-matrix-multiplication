import ColoopTripleScalars
import ColoopMixedIntersection

/-! Native old-station solo coefficient is exactly one, by its
literal isolated reciprocal product. Combine the two exact held
point/row directions without introducing a projective chart gauge. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem own_core_form (M N:Mat3 K) (n s f z:K) (hn:n≠0)
    (hN:N=n • primaryCore s f z)
    (hcol:M∈pointBank (Q:=Fin 3) (N.col 2)⊔K∙(oldMixedY:Mat3 K))
    (hrow:M∈rowOnlyBank (P:=Fin 3) (K∙N.row 2)⊔K∙(oldMixedY:Mat3 K))
    (ht:M 0 0+M 1 0=1):∃c:K,M=oldMixedY+c • primaryCore s f z:=by
  have hn2:N.col 2 2≠0:=by simp [Matrix.col,hN,primaryCore,Matrix.smul_apply,hn]
  obtain ⟨c,d,hc⟩:=point_row_mixed_intersection (N.col 2) (N.row 2) hn2 M hcol hrow
  rw [hc,hN] at ht
  have hscalar:d-c*n*n*s*z=1:=by
    simp [primaryCore,oldMixedY,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.col,Matrix.row,dyad,Matrix.vecMulVec_apply] at ht
    linear_combination ht
  refine ⟨c*n*n,?_⟩
  rw [hc,hN]
  ext p q;fin_cases p <;>fin_cases q <;>simp [primaryCore,oldMixedY,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.col,Matrix.row,dyad,Matrix.vecMulVec_apply] <;>try ring
  all_goals first | linear_combination hscalar | linear_combination -hscalar

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def ownAprobe:Mat3 K:=dyad (![0,0,1]:Vec3 K) ![1,0,0]

include D in
theorem ownedU5_trace_one:D.C.U5 0 0+D.C.U5 1 0=1:=by
  classical
  let T:=D.C.extend D.R
  let A:Mat3 K:=normalA 0
  let B:Mat3 K:=ownAprobe
  have hzero (j:TriangleSlots) (hj:j≠Sum.inl (5:Fin 11)):T.alpha A j*T.beta B j=0:=by
    by_cases hmem:j∈activeSlice T.rotate A
    · have hJ:j∈stationSet (Aidx 0):=by simpa [T,A,D.A_support 0] using hmem
      have hset:stationSet (Aidx 0)=({Sum.inl 0,Sum.inl 2,Sum.inl 5}:Finset TriangleSlots):=by decide
      rw [hset] at hJ
      simp only [Finset.mem_insert,Finset.mem_singleton] at hJ
      have he:j=Sum.inl (0:Fin 11)∨j=Sum.inl (2:Fin 11):=hJ.elim Or.inl (fun h=>h.elim Or.inr (fun he=>False.elim (hj he)))
      rcases he with rfl|rfl <;>simp [T,B,ownAprobe,MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,M3Foundation.TwoTriangle.Chart.extend,M3Foundation.TwoTriangle.Chart.V,
        M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,Fin.sum_univ_succ]
    · have hz:T.alpha A j=0:=by simpa [activeSlice,MatrixTape.alpha] using hmem
      rw [hz,zero_mul]
  have he:B*A=(T.alpha A (Sum.inl 5)*T.beta B (Sum.inl 5)) • T.W (Sum.inl 5):=by
    rw [←D.exact.mul_eq A B]
    apply Finset.sum_eq_single (Sum.inl 5)
    · intro j hj hne;rw [hzero j hne,zero_smul]
    · simp
  have hb:T.beta B (Sum.inl 5)=1:=by
    simp [T,B,ownAprobe,MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,M3Foundation.TwoTriangle.Chart.extend,M3Foundation.TwoTriangle.Chart.V,
      M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,dyad,Matrix.vecMulVec_apply,Fin.sum_univ_succ]
  have hA:T.alpha A (Sum.inl 5)=D.C.U5 0 0+D.C.U5 1 0:=by
    change Matrix.trace (normalA 0*D.C.U5)=_
    exact normalA_trace0 _
  rw [hb,hA,mul_one] at he
  have hh:=congrFun (congrFun he (2:Fin 3)) (0:Fin 3)
  have heq:D.C.U5 0 0+D.C.U5 1 0=1:=by
    simpa [T,A,B,ownAprobe,normalA0_matrix,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,
      M3Foundation.TwoTriangle.Chart.extend,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply] using hh.symm
  exact heq

theorem ownedV8_trace_one (hmax:AtomBound6 (K:=K)):D.C.V8 0 0+D.C.V8 1 0=1:=(D.cycleChart hmax).ownedU5_trace_one

theorem ownedW10_trace_one (hmax:AtomBound6 (K:=K)):D.C.W10 0 0+D.C.W10 1 0=1:=((D.cycleChart hmax).cycleChart hmax).ownedU5_trace_one

end ExactTriangleChart
#print axioms own_core_form
#print axioms ExactTriangleChart.ownedU5_trace_one
#print axioms ExactTriangleChart.ownedV8_trace_one
#print axioms ExactTriangleChart.ownedW10_trace_one
end M3TwoTriangle
