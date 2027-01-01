import ColoopZeroStarQuotients
import TriangleSymmetryMasks

/-! Transposed literal relation code is unchanged by the invertible
physical gauge. Apply the single zero-star exclusion to the
reflected chart. The maximality premise is exactly the same one
needed to transport exhaustive old-station covers, never a new
atom-shape premise. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar
local notation "TMinus" => M3Foundation.TwoTriangle.minusStar
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TRev" => M3Foundation.TwoTriangle.reverse

def triRefLin:Mat3 K→ₗ[K]Mat3 K where
  toFun:=triRef
  map_add' A B:=by
    rw [triRef_formula,triRef_formula,triRef_formula]
    ext p q;fin_cases p <;>fin_cases q <;>simp [Matrix.add_apply] <;>ring
  map_smul' c A:=by
    rw [triRef_formula,triRef_formula]
    ext p q;fin_cases p <;>fin_cases q <;>simp [Matrix.smul_apply,smul_eq_mul] <;>ring

theorem triRef_involutive:Function.Involutive (triRef (K:=K)):=by
  intro M
  rw [triRef_formula,triRef_formula]
  ext p q;fin_cases p <;>fin_cases q <;>simp <;>ring

theorem triRef_relation (v:Fin 10→Mat3 K):relationSpace (fun i=>triRef (v i))=relationSpace v:=by
  ext d
  change (d∈(bankMap (K:=K) (fun i=>triRef (v i))).ker)↔(d∈(bankMap (K:=K) v).ker)
  simp only [LinearMap.mem_ker]
  change (bankMap (K:=K) (fun i=>triRef (v i))) d=0↔(bankMap (K:=K) v) d=0
  change (∑i:Fin 10,d i • triRef (v i))=0↔(∑i:Fin 10,d i • v i)=0
  have he:triRefLin (∑i:Fin 10,d i • v i)=∑i:Fin 10,d i • triRef (v i):=by simp [map_sum,map_smul,triRefLin]
  rw [←he]
  constructor
  · intro h
    apply triRef_involutive.injective
    change triRefLin (∑i:Fin 10,d i • v i)=triRefLin 0
    rw [h,map_zero]
  · intro h;rw [h,map_zero]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem VColoop_starW_ne (i:Fin 10) (h:D.VColoop i):maskEval TPlus (D.R.W i)≠0:=by
  intro hz
  obtain ⟨P⟩:=D.VColoop_selector i h
  exact P.zeroStar_impossible hz

theorem trans_VColoop (hmax:AtomBound6 (K:=K)) (i:Fin 10): (D.transChart hmax).VColoop i↔D.VColoop i:=by
  unfold VColoop
  change (∀d∈relationSpace (fun j=>triRef (D.R.V j)),d i=0)↔_
  rw [triRef_relation]

theorem VColoop_starU_ne (hmax:AtomBound6 (K:=K)) (i:Fin 10) (h:D.VColoop i):maskEval TMinus (D.R.U i)≠0:=by
  intro hz
  have hh:=(D.transChart hmax).VColoop_starW_ne i ((D.trans_VColoop hmax i).mpr h)
  apply hh
  change maskEval TPlus (triRef (D.R.U i))=0
  rw [triRef_plus _ (D.residual_U_constraints i).1 (D.residual_U_constraints i).2,hz]
  funext j;fin_cases j <;>simp [negFirst2]

theorem VColoop_tops_zero (hmax:AtomBound6 (K:=K)) (i:Fin 10) (h:D.VColoop i):
    maskEval (TFwd (D.C.x 5)) (D.R.U i)=0∧maskEval (TRev (D.C.x 1)) (D.R.W i)=0:=
  ⟨(D.VColoop_forward_inactive i h).resolve_right (D.VColoop_starW_ne i h),
    (D.VColoop_reverse_inactive i h).resolve_right (D.VColoop_starU_ne hmax i h)⟩

end ExactTriangleChart
#print axioms triRef_relation
#print axioms ExactTriangleChart.VColoop_starW_ne
#print axioms ExactTriangleChart.VColoop_starU_ne
#print axioms ExactTriangleChart.VColoop_tops_zero
end M3TwoTriangle
