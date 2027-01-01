import TwoTriangleOuterSection

/-! A group with fixed two star-mask directions has every normalized
physical supported tester in a literal 2×2 row/column bank. The
direction parameters are homogeneous, including pure second. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar
local notation "TMinus" => M3Foundation.TwoTriangle.minusStar

def groupColPlane (θ:Fin 2→K):Submodule K (Vec3 K):=
  Submodule.span K ({![0,1,0],![θ 0,0,θ 1]}:Set (Vec3 K))
def groupRowPlane (η:Fin 2→K):Submodule K (Vec3 K):=
  Submodule.span K ({![1,1,0],![0,-η 0,η 1]}:Set (Vec3 K))

theorem plus_mask_col (M:Mat3 K) (θ:Fin 2→K)
    (h:maskEval TPlus M∈K∙θ):(M.col 2)∈groupColPlane θ:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  have h0:c*θ 0=M 0 2:=by
    simpa [maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord,Pi.smul_apply,smul_eq_mul] using congrFun hc (0:Fin 2)
  have h1:c*θ 1=M 2 2:=by
    simpa [maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord,Pi.smul_apply,smul_eq_mul] using congrFun hc (1:Fin 2)
  have he:M.col 2=M 1 2 • (![0,1,0]:Vec3 K)+c • (![θ 0,0,θ 1]:Vec3 K):=by
    funext j
    fin_cases j <;>simp [Matrix.col,Pi.smul_apply,Pi.add_apply,smul_eq_mul,h0,h1]
  rw [he]
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem minus_mask_row (M:Mat3 K) (η:Fin 2→K)
    (h:maskEval TMinus M∈K∙η):(M.row 2)∈groupRowPlane η:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  have h0:c*η 0=M 2 0-M 2 1:=by
    simpa [maskEval,M3Foundation.TwoTriangle.minusStar,M3Foundation.TwoTriangle.ev_coord,M3Foundation.TwoTriangle.ev_sub,
      Pi.smul_apply,smul_eq_mul] using congrFun hc (0:Fin 2)
  have h1:c*η 1=M 2 2:=by
    simpa [maskEval,M3Foundation.TwoTriangle.minusStar,M3Foundation.TwoTriangle.ev_coord,Pi.smul_apply,smul_eq_mul] using congrFun hc (1:Fin 2)
  have he:M.row 2=M 2 0 • (![1,1,0]:Vec3 K)+c • (![0,-η 0,η 1]:Vec3 K):=by
    funext j
    fin_cases j <;>simp [Matrix.row,Pi.smul_apply,Pi.add_apply,smul_eq_mul,h1]
    linear_combination h0
  rw [he]
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

def groupDoublePlane (θ η:Fin 2→K):Submodule K (Mat3 K):=
  columnBank (groupColPlane θ)⊓rowOnlyBank (groupRowPlane η)

theorem dyad_group_plane (θ η:Fin 2→K) (u v:Vec3 K)
    (hu:u∈groupColPlane θ) (hv:v∈groupRowPlane η):dyad u v∈groupDoublePlane θ η:=by
  constructor
  · intro j
    have he:(fun i=>(dyad u v) i j)=v j • u:=by
      funext i;simp [dyad,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [he];exact Submodule.smul_mem _ _ hu
  · change (dyad u v).transpose∈columnBank (groupRowPlane η)
    intro j
    have he:(fun i=>(dyad u v).transpose i j)=u j • v:=by
      funext i;simp [dyad,Matrix.vecMulVec_apply,Matrix.transpose_apply,Pi.smul_apply,smul_eq_mul]
    rw [he];exact Submodule.smul_mem _ _ hv

namespace ExactTriangleChart
variable {K:Type*} [Field K] (D:ExactTriangleChart K)

theorem normalized_V_group_plane (B:D.normalV.normalSpace) (J:Finset (Fin 10))
    (hJ:D.normalV.normalMap B∈coordinateSupport J) (θ η:Fin 2→K)
    (hW:∀i∈J,maskEval TPlus (D.R.W i)∈K∙θ)
    (hU:∀i∈J,maskEval TMinus (D.R.U i)∈K∙η):
    B.val∈groupDoublePlane θ η:=by
  rw [D.normalized_V_outer_sum B J hJ]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  exact dyad_group_plane θ η _ _ (plus_mask_col _ _ (hW i hi)) (minus_mask_row _ _ (hU i hi))

end ExactTriangleChart
#print axioms plus_mask_col
#print axioms minus_mask_row
#print axioms ExactTriangleChart.normalized_V_group_plane
end M3TwoTriangle
