import ColoopSelector
import TriangleSymmetryBase
import CommonStarSandwichBase
import PointProjectionBudget

/-! Native two-dimensional common-column family from a coloop
whose forward incoming physical star has vanished. All literal
support claims use a conservative full support, including possibly
inactive old labels. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar

namespace ExactTriangleChart
namespace VColoopData
variable {D:ExactTriangleChart K} {i:Fin 10} (P:D.VColoopData i)

def zeroStarRow (_P:D.VColoopData i):Vec3 K:=D.R.W i 1 2 • (D.R.U i).row 2

theorem zeroStar_outer (hz:maskEval TPlus (D.R.W i)=0):P.B.val=dyad (![0,1,0]:Vec3 K) P.zeroStarRow:=by
  have h0:D.R.W i 0 2=0:=by simpa [maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord] using congrFun hz (0:Fin 2)
  have h2:D.R.W i 2 2=0:=by simpa [maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord] using congrFun hz (1:Fin 2)
  rw [P.outer]
  ext p q;fin_cases p <;>simp [dyad,Matrix.vecMulVec_apply,Matrix.col,Matrix.row,zeroStarRow,Pi.smul_apply,smul_eq_mul,h0,h2]

theorem zeroStarRow_not_line (hz:maskEval TPlus (D.R.W i)=0):P.zeroStarRow∉K∙(![0,1,0]:Vec3 K):=by
  intro hr
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hr
  have he:P.B.val=c • (normalB 0:Mat3 K):=by
    rw [P.zeroStar_outer hz,←hc,show (normalB 0:Mat3 K)=normalA 1 from rfl,normalA1_matrix]
    ext p q;fin_cases p <;>fin_cases q <;>simp [dyad,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  have hb:=P.beta_eval i
  change D.R.betaLin P.B.val i=_ at hb
  rw [he,map_smul] at hb
  have hzero:=beta_residual_zero (D.C.extend D.R) D.R (fun B i=>rfl) (normalB 0) (Bidx 0) (D.B_support 0)
  rw [hzero,smul_zero] at hb
  simp at hb

def zeroStarPlane:Submodule K (Vec3 K):=Submodule.span K ({(![0,1,0]:Vec3 K),P.zeroStarRow}:Set (Vec3 K))

theorem zeroStarPlane_rank (hz:maskEval TPlus (D.R.W i)=0):Module.finrank K P.zeroStarPlane=2:=by
  have hli:LinearIndependent K (![(![0,1,0]:Vec3 K),P.zeroStarRow]:Fin 2→Vec3 K):=by
    apply (LinearIndependent.pair_iff' e1_ne_vec).mpr
    intro c he
    exact P.zeroStarRow_not_line hz (Submodule.mem_span_singleton.mpr ⟨c,he⟩)
  have hh:=finrank_span_eq_card hli
  have hset:Set.range (![(![0,1,0]:Vec3 K),P.zeroStarRow]:Fin 2→Vec3 K)=({(![0,1,0]:Vec3 K),P.zeroStarRow}:Set (Vec3 K)):=by
    ext x;constructor
    · rintro ⟨j,rfl⟩;fin_cases j <;>simp
    · intro hx;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl;exact ⟨0,rfl⟩;exact ⟨1,rfl⟩
  rw [hset,Fintype.card_fin] at hh
  exact hh

theorem zeroStar_family (hz:maskEval TPlus (D.R.W i)=0) (M:Mat3 K)
    (hM:M∈commonColSlice (![0,1,0]:Vec3 K) P.zeroStarPlane):
    ∃a b:K,M=a • normalB 0+b • P.B.val:=by
  obtain ⟨r,hr,rfl⟩:=hM
  obtain ⟨a,b,he⟩:=(Submodule.mem_span_pair).mp hr
  refine ⟨a,b,?_⟩
  change commonColLin (![0,1,0]:Vec3 K) r=_
  rw [←he,map_add,map_smul,map_smul,P.zeroStar_outer hz]
  have hN:commonColLin (![0,1,0]:Vec3 K) (![0,1,0]:Vec3 K)=normalB 0:=by
    change dyad (![0,1,0]:Vec3 K) (![0,1,0]:Vec3 K)=normalB 0
    rw [show (normalB 0:Mat3 K)=normalA 1 from rfl,normalA1_matrix]
    ext p q;fin_cases p <;>fin_cases q <;>simp [dyad,Matrix.vecMulVec_apply]
  rw [hN]
  rfl

theorem zeroStar_beta8:D.betaKnown P.B.val 8=0:=by
  rw [D.betaKnown_eq_raw]
  exact (D.normalized_V_raw_solos P.B).2

theorem zeroStar_known_zero (hz:maskEval TPlus (D.R.W i)=0) (k:Fin 11)
    (hk:k∉({0,1,2,4,5,7,9,10}:Finset (Fin 11))):D.betaKnown P.B.val k=0:=by
  fin_cases k <;>try exact False.elim (hk (by decide))
  · change D.betaKnown P.B.val 3=0
    rw [D.betaKnown3,P.zeroStar_outer hz]
    simp [dyad,Matrix.vecMulVec_apply]
  · change D.betaKnown P.B.val 6=0
    rw [D.betaKnown6,P.zeroStar_outer hz]
    simp [dyad,Matrix.vecMulVec_apply]
  · exact P.zeroStar_beta8

theorem zeroStar_known_small (hz:maskEval TPlus (D.R.W i)=0) (hr:P.zeroStarRow 0=0) (k:Fin 11)
    (hk:k∉({1,4,7,9,10}:Finset (Fin 11))):D.betaKnown P.B.val k=0:=by
  fin_cases k <;>try exact False.elim (hk (by decide))
  · change D.betaKnown P.B.val 0=0
    rw [D.betaKnown0,P.zeroStar_outer hz]
    simp [dyad,Matrix.vecMulVec_apply,hr]
  · change D.betaKnown P.B.val 2=0
    rw [D.betaKnown2,P.zeroStar_outer hz]
    simp [dyad,Matrix.vecMulVec_apply,hr]
  · change D.betaKnown P.B.val 3=0
    rw [D.betaKnown3,P.zeroStar_outer hz]
    simp [dyad,Matrix.vecMulVec_apply]
  · change D.betaKnown P.B.val 5=0
    rw [D.betaKnown5,P.zeroStar_outer hz]
    simp [dyad,Matrix.vecMulVec_apply,hr]
  · change D.betaKnown P.B.val 6=0
    rw [D.betaKnown6,P.zeroStar_outer hz]
    simp [dyad,Matrix.vecMulVec_apply]
  · exact P.zeroStar_beta8

end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.VColoopData.zeroStar_outer
#print axioms ExactTriangleChart.VColoopData.zeroStarPlane_rank
#print axioms ExactTriangleChart.VColoopData.zeroStar_family
#print axioms ExactTriangleChart.VColoopData.zeroStar_known_zero
#print axioms ExactTriangleChart.VColoopData.zeroStar_known_small
end M3TwoTriangle
