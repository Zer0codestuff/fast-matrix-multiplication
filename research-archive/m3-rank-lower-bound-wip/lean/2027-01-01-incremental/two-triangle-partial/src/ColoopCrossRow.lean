import ColoopCrossSelector

/-! The exact native Wspan controls the entire first row, not just
a scalar core coordinate. The two adjusted top zeros at the
adjacent U coloop then give the shifted row-ratio equation. This
works even when its forward shear is zero. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def shiftedRows (s:K):Mat3 K→ₗ[K]Vec3 K where
  toFun M:=M.row 0+s • M.row 2
  map_add' A B:=by funext q;simp [Matrix.row,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.add_apply] <;>ring
  map_smul' c A:=by funext q;simp [Matrix.row,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply] <;>ring

namespace ExactTriangleChart
namespace VColoopData
namespace BothUnitShape
variable {D:ExactTriangleChart K} {i:Fin 10} {P:D.VColoopData i} (S:P.BothUnitShape)

include S in
theorem primary_W_shifted_row (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    shiftedRows (D.C.x 1) (D.R.W i)∈K∙(![1,1,0]:Vec3 K):=by
  classical
  let f:=shiftedRows (D.C.x 1)
  let H:=K∙(![1,1,0]:Vec3 K)
  have hle:pointBank (Q:=Fin 3) P.cLeft⊔K∙D.C.W 0≤H.comap f:=by
    apply sup_le
    · intro M hM
      have he:f M=0:=by
        funext q
        obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hM q)
        have h0:=congrFun hc (0:Fin 3)
        have h2:=congrFun hc (2:Fin 3)
        change c*P.cLeft 0=M 0 q at h0
        change c*P.cLeft 2=M 2 q at h2
        change M 0 q+D.C.x 1*M 2 q=0
        rw [←h0,←h2,S.t0]
        ring
      change f M∈H
      rw [he];exact Submodule.zero_mem _
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      change f (D.C.W 0)∈H
      have he:f (D.C.W 0)=(![1,1,0]:Vec3 K):=by
        funext q;fin_cases q <;>simp [shiftedRows,f,S.W0_literal,dyad,Matrix.vecMulVec_apply,Matrix.row,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [he];exact Submodule.subset_span (by simp [H])
  rw [S.primaryOutside_Wspan hx1 hr0] at hle
  have hw:Sum.inr i∈S.primaryOutside:=by simp [primaryOutside,oldKnownSet_inr_iff]
  exact hle (Submodule.subset_span ⟨⟨Sum.inr i,hw⟩,rfl⟩)

include S in
theorem primary_W_row0_formula (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    D.R.W i 0 1=D.C.x 1*(D.R.W i 2 0-D.R.W i 2 1)∧D.R.W i 0 2= -D.C.x 1*D.R.W i 2 2:=by
  have hW1: (D.R.W i).row 1=0:=S.primaryOutside_Wrow1_zero hx1 hr0 (Sum.inr i) (by simp [primaryOutside,oldKnownSet_inr_iff])
  have hw10:D.R.W i 1 0=0:=congrFun hW1 (0:Fin 3)
  have hw00:D.R.W i 0 0=0:=by rw [(D.residual_W_constraints i).1,hw10,neg_zero]
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (S.primary_W_shifted_row hx1 hr0)
  have h0:=congrFun hc (0:Fin 3)
  have h1:=congrFun hc (1:Fin 3)
  have h2:=congrFun hc (2:Fin 3)
  simp [shiftedRows,Matrix.row,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hw00] at h0 h1 h2
  constructor
  · linear_combination h0-h1
  · linear_combination -h2

include S in
theorem primary_cross_row_relation (hmax:AtomBound6 (K:=K)) (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    D.R.W i 2 1-D.R.W i 2 0= -D.C.x 3*D.R.W i 2 2:=by
  have hU:=S.primary_cross_UColoop hx1 hr0
  let Q:ExactTriangleChart K:=(D.cycleChart hmax).cycleChart hmax
  have hc:Q.VColoop i:=(D.UColoop_transported hmax i).mpr hU
  have hz:maskEval (M3Foundation.TwoTriangle.forward (D.C.x 3)) (D.R.W i)=0:=(Q.VColoop_tops_zero hmax i hc).1
  have htop:=congrFun hz (1:Fin 2)
  simp [maskEval,M3Foundation.TwoTriangle.forward,M3Foundation.TwoTriangle.ev_add,M3Foundation.TwoTriangle.ev_smul,M3Foundation.TwoTriangle.ev_coord] at htop
  obtain ⟨h1,h2⟩:=S.primary_W_row0_formula hx1 hr0
  apply mul_left_cancel₀ hx1
  linear_combination -htop+h1+D.C.x 3*h2

end BothUnitShape
end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.primary_W_shifted_row
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.primary_cross_row_relation
end M3TwoTriangle
