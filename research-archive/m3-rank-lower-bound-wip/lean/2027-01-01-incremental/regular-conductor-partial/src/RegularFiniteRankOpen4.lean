import RegularFixedGenericSource
/-! Simultaneous generic maximal rank for finitely many four-column
linear families.  At one injective sample choose a linear left inverse;
its projected 4×4 determinant is a nonzero polynomial.  This avoids a
separate general minor-rank theorem. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native
variable {K V J : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype J]

noncomputable def fourColumnMap (F:Fin 4→(Fin 3→K)→ₗ[K]V) (eta:Fin 3→K) : (Fin 4→K)→ₗ[K]V where
  toFun x:=∑ i,x i•F i eta
  map_add' x y:=by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' t x:=by simp [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

def projectedFourMatrix (F:Fin 4→(Fin 3→K)→ₗ[K]V) (L:V→ₗ[K](Fin 4→K)) (eta:Fin 3→K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun p q=>L (F q eta) p

theorem projectedFourMatrix_mulVec (F:Fin 4→(Fin 3→K)→ₗ[K]V) (L:V→ₗ[K](Fin 4→K)) (eta:Fin 3→K) (x:Fin 4→K) :
    (projectedFourMatrix F L eta).mulVec x=L (fourColumnMap F eta x) := by
  funext p
  simp [projectedFourMatrix,Matrix.mulVec,dotProduct,fourColumnMap,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

noncomputable def projectedFourPolynomial (F:Fin 4→(Fin 3→K)→ₗ[K]V) (L:V→ₗ[K](Fin 4→K)) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3) K) :=
  Matrix.of fun p q=>∑ j,MvPolynomial.C (L (F q (unitVec j)) p)*MvPolynomial.X j

theorem projectedFourPolynomial_eval (F:Fin 4→(Fin 3→K)→ₗ[K]V) (L:V→ₗ[K](Fin 4→K)) (eta:Fin 3→K) :
    (projectedFourPolynomial F L).map (MvPolynomial.eval eta)=projectedFourMatrix F L eta := by
  ext p q
  have he:eta=∑ j,eta j•unitVec j:=by funext j;simp [unitVec,Pi.single_apply]
  change MvPolynomial.eval eta (∑ j,MvPolynomial.C (L (F q (unitVec j)) p)*MvPolynomial.X j)=L (F q eta) p
  conv_rhs=>rw [he,map_sum,map_sum]
  simp [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem projectedFourDet_nonzero (F:Fin 4→(Fin 3→K)→ₗ[K]V) (eta:Fin 3→K) (L:V→ₗ[K](Fin 4→K))
    (hL:L.comp (fourColumnMap F eta)=LinearMap.id) : (projectedFourPolynomial F L).det≠0 := by
  have hM:projectedFourMatrix F L eta=1:=by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro x
    change (projectedFourMatrix F L eta).mulVec x=(1:Matrix (Fin 4) (Fin 4) K).mulVec x
    rw [projectedFourMatrix_mulVec,Matrix.one_mulVec]
    exact congrFun (congrArg (fun M:(Fin 4→K)→ₗ[K](Fin 4→K)=>M.toFun) hL) x
  intro hz
  have hh:=congrArg (MvPolynomial.eval eta) hz
  rw [RingHom.map_det] at hh
  change ((projectedFourPolynomial F L).map (MvPolynomial.eval eta)).det=MvPolynomial.eval eta 0 at hh
  rw [projectedFourPolynomial_eval,hM,Matrix.det_one,map_zero] at hh
  exact one_ne_zero hh

theorem projectedFourDet_eval_injective (F:Fin 4→(Fin 3→K)→ₗ[K]V) (eta:Fin 3→K) (L:V→ₗ[K](Fin 4→K))
    (hL:MvPolynomial.eval eta (projectedFourPolynomial F L).det≠0) : Function.Injective (fourColumnMap F eta) := by
  rw [RingHom.map_det] at hL
  change ((projectedFourPolynomial F L).map (MvPolynomial.eval eta)).det≠0 at hL
  rw [projectedFourPolynomial_eval] at hL
  intro x y he
  apply Matrix.mulVec_injective_of_det_ne_zero hL
  rw [projectedFourMatrix_mulVec,projectedFourMatrix_mulVec,he]

theorem finite_fourColumn_rank_open (F:J→Fin 4→(Fin 3→K)→ₗ[K]V) :
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→
      ∀ j x,Function.Injective (fourColumnMap (F j) x)→Function.Injective (fourColumnMap (F j) eta) := by
  classical
  let Good:={j:J//∃ x,Function.Injective (fourColumnMap (F j) x)}
  have he (j:Good):∃ x,∃ L:V→ₗ[K](Fin 4→K),L.comp (fourColumnMap (F j.val) x)=LinearMap.id:=by
    obtain ⟨x,hx⟩:=j.property
    obtain ⟨L,hL⟩:=(fourColumnMap (F j.val) x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hx)
    exact ⟨x,L,hL⟩
  choose x L hL using he
  let f:Good→MvPolynomial (Fin 3) K:=fun j=>(projectedFourPolynomial (F j.val) (L j)).det
  obtain ⟨p,hp,hgen⟩:=MMRank.polynomial_open_finset f (fun j=>projectedFourDet_nonzero (F j.val) (x j) (L j) (hL j))
  refine ⟨p,hp,fun eta he j y hy=>?_⟩
  let j':Good:=⟨j,⟨y,hy⟩⟩
  exact projectedFourDet_eval_injective (F j) eta (L j') (hgen eta he j')

#print axioms finite_fourColumn_rank_open
end M3Atoms
