import HinvMappedProbes

/-! The coordinate normal determinant guard follows from the
actual physical rank-one normal guard by the invertible row gauge. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {F:Type*} [Field F]

theorem hinv_chart_rankone_guard {r:Fin 7→Fin 3→F} {G:MatThree F}
    (D:HinvCoordinateChart r G) (hG:G.det≠0)
    (b:Fin 2→Fin 4×Fin 2→F)
    (hdet:∀X:D.N,∀u s:Fin 3→F,u≠0→s≠0→X.val=Matrix.vecMulVec s u→
      (normalPairFrame D.N D.B b X).det≠0):
    RankOneResponseGuard D.M (chartResponseFrame D b) := by
  intro y hMy hAdj
  obtain ⟨u,v,hu,hv,hUv⟩:=matrix_adjugate_zero_outer (D.M y) hMy hAdj
  let w:=G.transpose.mulVec v
  have hw:w≠0:=by
    intro hz
    have hh:=Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,hz⟩
    rw [Matrix.det_transpose] at hh
    exact hG hh
  have hPhy:(D.B.equivFun.symm y).val=Matrix.vecMulVec u w:=by
    rw [D.hPhysical,hUv,Matrix.vecMulVec_mul,←Matrix.mulVec_transpose]
  exact hdet (D.B.equivFun.symm y) w u hw hu hPhy

set_option pp.fullNames true
#print axioms hinv_chart_rankone_guard
end M3Integration
