import StarGroupCodeRank

/-! Physical annihilator of the fixed-star tester column plane.
This converts a saturated normalized tester dimension into the
literal row-point cap, not an ordinary four-dimensional cap. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def groupColNormal (θ:Fin 2→K):Vec3 K:=![θ 1,0,-θ 0]

theorem groupColNormal_ne (θ:Fin 2→K) (hθ:θ≠0):groupColNormal θ≠0:=by
  intro he
  apply hθ
  funext j;fin_cases j
  · simpa [groupColNormal] using congrFun he (2:Fin 3)
  · exact congrFun he (0:Fin 3)

theorem groupColPlane_ann_line (θ:Fin 2→K) (hθ:θ≠0) (r:Vec3 K)
    (hr₁:r 1=0) (hr:r 0*θ 0+r 2*θ 1=0):r∈K∙groupColNormal θ:=by
  classical
  by_cases h0:θ 0=0
  · have h1:θ 1≠0:=by intro he;apply hθ;funext j;fin_cases j <;>assumption
    have hr₂:r 2=0:=by
      rw [h0,mul_zero,zero_add] at hr
      exact (mul_eq_zero.mp hr).resolve_right h1
    refine Submodule.mem_span_singleton.mpr ⟨r 0/θ 1,?_⟩
    funext j;fin_cases j <;>simp [groupColNormal,h0,hr₁,hr₂,Pi.smul_apply,smul_eq_mul,h1]
  · refine Submodule.mem_span_singleton.mpr ⟨-r 2/θ 0,?_⟩
    funext j;fin_cases j <;>simp [groupColNormal,hr₁,Pi.smul_apply,smul_eq_mul] <;>field_simp [h0] <;>linear_combination -hr

theorem groupColPlane_trace_ann (θ:Fin 2→K) (hθ:θ≠0) (M:Mat3 K)
    (h:∀B∈columnBank (Q:=Fin 3) (groupColPlane θ),tracePairLin B M=0):
    M∈rowOnlyBank (P:=Fin 3) (K∙groupColNormal θ):=by
  classical
  have hprobe (a:Vec3 K) (ha:a∈groupColPlane θ) (q:Fin 3):tracePairLin (dyad a (basisE q)) M=0:=by
    apply h
    intro j
    have he:(fun p=>dyad a (basisE q) p j)=basisE (K:=K) q j • a:=by
      funext p;simp [dyad,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [he];exact Submodule.smul_mem _ _ ha
  have hev (a:Vec3 K) (q:Fin 3):tracePairLin (dyad a (basisE q)) M=dotProduct (M.row q) a:=by
    simp [tracePairLin,dyad,Matrix.vecMulVec_apply,basisE,dotProduct,Matrix.row,Fin.sum_univ_succ] <;>fin_cases q <;>simp <;>ring
  intro q
  have h1:=hprobe (![0,1,0]:Vec3 K) (Submodule.subset_span (by simp [groupColPlane])) q
  have ht:=hprobe (![θ 0,0,θ 1]:Vec3 K) (Submodule.subset_span (by simp [groupColPlane])) q
  rw [hev] at h1 ht
  apply groupColPlane_ann_line θ hθ
  · simpa [dotProduct,Fin.sum_univ_succ,Matrix.row] using h1
  · simpa [dotProduct,Fin.sum_univ_succ,Matrix.row] using ht

#print axioms groupColNormal_ne
#print axioms groupColPlane_ann_line
#print axioms groupColPlane_trace_ann
end M3TwoTriangle
