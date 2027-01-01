import H5FiniteRootPhysical

/-! The canonical finite root's actual coefficients are its quartic
root-division polynomial evaluated on every active node. -/
noncomputable section
namespace M3Integration
open Classical Module Polynomial M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem h5_finite_root_gamma
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (S:RationalZeroStationData T)
    (N:H5LeftNullData S.r) (z:SourceField K) (hz:(quinticPoly N.b).eval z=0) (i:I):
    (symbolicTape T).gamma (Matrix.vecMulVec (S.A (affineQuad z)) (h5FiniteRootRow N z)) i=
      S.w i*(quarticPoly (quinticRootCoeffs z N.b)).eval (S.t (S.g i)) := by
  let q:=quinticRootCoeffs z N.b
  let C:=∑j:Fin 5,q j • S.C j
  have hz':∑j:Fin 6,N.b j*z^j.val=0:=by rwa [←quinticPoly_eval]
  have hG:rationalRowGauge S.A*C=quarticHankelTest S.r q:=by
    simp [C,quarticHankelTest,Matrix.mul_sum,Matrix.mul_smul,rationalRowGauge_test T S]
  have hRow:rationalRowGauge S.A*C=Matrix.vecMulVec (affineQuad z) (h5FiniteRootRow N z):=by
    rw [hG]
    exact hankel_left_null_root_rankone S.r N.b z N.h0 N.h1 hz'
  have hOuter:C=Matrix.vecMulVec (S.A (affineQuad z)) (h5FiniteRootRow N z):=
    root_test_ungauge _ (rationalRowGauge_det_ne_zero S.A) S.A
      (fun x=>by rw [rationalRowGauge_mulVec_symm,S.A.symm_apply_apply]) C _ _ hRow
  rw [←hOuter,quarticPoly_eval]
  change (symbolicTape T).gammaLin (∑j:Fin 5,q j • S.C j) i=_
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,MatrixTape.gammaLin_apply,S.hC,conicWord,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

set_option pp.fullNames true
#print axioms h5_finite_root_gamma
end M3Integration
