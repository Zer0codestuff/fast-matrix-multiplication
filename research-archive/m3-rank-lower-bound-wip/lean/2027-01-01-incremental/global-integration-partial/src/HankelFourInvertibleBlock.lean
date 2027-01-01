import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Common invertible response block in the rank-four Hankel
chart excludes every off-conic evaluated column. A direct
two-by-two elimination is valid in every characteristic. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
variable {F:Type*} [Field F]

theorem offConic_common_block_zero
    (B:Matrix (Fin 2) (Fin 2) F) (hB:B.det≠0)
    (a0 a1 a2 alpha beta:F) (hΔ:a0*a2-a1^2≠0)
    (m0 m1 m2:Fin 2→F)
    (h0:a0 • m0+a1 • m1=alpha • B.col 0)
    (h1:a0 • m1+a1 • m2=alpha • B.col 1)
    (h2:a1 • m0+a2 • m1=beta • B.col 0)
    (h3:a1 • m1+a2 • m2=beta • B.col 1):
    m0=0∧m1=0∧m2=0 := by
  let c:=a0*beta-a1*alpha
  let d:=a2*alpha-a1*beta
  have he:c • B.col 0=d • B.col 1:=by
    funext j
    have e0:=congrFun h0 j
    have e1:=congrFun h1 j
    have e2:=congrFun h2 j
    have e3:=congrFun h3 j
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Matrix.col,Matrix.transpose_apply] at e0 e1 e2 e3 ⊢
    dsimp [c,d]
    linear_combination -(a0*e2-a1*e0)+(a2*e1-a1*e3)
  have he0:B.mulVec ![c,-d]=0:=by
    funext j
    have hh:=congrFun he j
    simp only [Pi.smul_apply,smul_eq_mul,Matrix.col,Matrix.transpose_apply] at hh
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    linear_combination hh
  have he1:(![c,-d]:Fin 2→F)=0:=by
    have hh:=congrArg (fun x:Fin 2→F=>B.adjugate.mulVec x) he0
    rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left hB
  have hc:c=0:=congrFun he1 0
  have hd:d=0:=by
    have hh:=congrFun he1 1
    change -d=0 at hh
    exact neg_eq_zero.mp hh
  have hα:alpha=0:=by
    apply (mul_eq_zero.mp (show (a0*a2-a1^2)*alpha=0 from by
      dsimp [c,d] at hc hd
      linear_combination a0*hd+a1*hc)).resolve_left hΔ
  have hβ:beta=0:=by
    apply (mul_eq_zero.mp (show (a0*a2-a1^2)*beta=0 from by
      dsimp [c,d] at hc hd
      linear_combination a2*hc+a1*hd)).resolve_left hΔ
  rw [hα,zero_smul] at h0 h1
  rw [hβ,zero_smul] at h2 h3
  have hm0:m0=0:=by
    funext j
    have e0:=congrFun h0 j
    have e2:=congrFun h2 j
    simp only [Pi.smul_apply,Pi.add_apply,Pi.zero_apply,smul_eq_mul] at e0 e2 ⊢
    exact (mul_eq_zero.mp (show (a0*a2-a1^2)*m0 j=0 from by linear_combination a2*e0-a1*e2)).resolve_left hΔ
  have hm1:m1=0:=by
    funext j
    have e0:=congrFun h0 j
    have e2:=congrFun h2 j
    simp only [Pi.smul_apply,Pi.add_apply,Pi.zero_apply,smul_eq_mul] at e0 e2 ⊢
    exact (mul_eq_zero.mp (show (a0*a2-a1^2)*m1 j=0 from by linear_combination a0*e2-a1*e0)).resolve_left hΔ
  have hm2:m2=0:=by
    funext j
    have e1:=congrFun h1 j
    have e3:=congrFun h3 j
    simp only [Pi.smul_apply,Pi.add_apply,Pi.zero_apply,smul_eq_mul] at e1 e3 ⊢
    exact (mul_eq_zero.mp (show (a0*a2-a1^2)*m2 j=0 from by linear_combination a0*e3-a1*e1)).resolve_left hΔ
  exact ⟨hm0,hm1,hm2⟩

set_option pp.fullNames true
#print axioms offConic_common_block_zero
end M3Integration
