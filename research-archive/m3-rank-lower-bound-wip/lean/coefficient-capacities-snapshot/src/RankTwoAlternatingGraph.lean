import RankTwoSingularChart
/-! The full-cross graph case of the three-dimensional singular
row-evaluation space, reduced to alternating matrices by elementary
coefficient comparison and a fixed shear. -/
open scoped BigOperators Matrix Polynomial
namespace M3Native
variable {K:Type*} [Field K] [Infinite K]

def rankTwoGraphChart (B C:Matrix (Fin 2) (Fin 2) K) (κ a x y:K) :
    Matrix (Fin 3) (Fin 3) K :=
  !![a+x*B 0 0+y*C 0 0, x*B 0 1+y*C 0 1, x;
     x*B 1 0+y*C 1 0, a+x*B 1 1+y*C 1 1, y;
     -κ*y,κ*x,0]

theorem rankTwoGraphChart_det (B C:Matrix (Fin 2) (Fin 2) K) (κ a x y:K) :
    (rankTwoGraphChart B C κ a x y).det=
      κ*(B 1 0*x^3+(B 1 1+C 1 0-B 0 0)*x^2*y+
        (C 1 1-B 0 1-C 0 0)*x*y^2-C 0 1*y^3) := by
  simp [rankTwoGraphChart,Matrix.det_fin_three]
  ring

theorem rankTwoGraphChart_coeffs (B C:Matrix (Fin 2) (Fin 2) K) (κ:K) (hκ:κ≠0)
    (h:∀ a x y:K,(rankTwoGraphChart B C κ a x y).det=0) :
    B 1 0=0 ∧ C 0 1=0 ∧ B 1 1+C 1 0=B 0 0 ∧ C 1 1=B 0 1+C 0 0 := by
  let p:K[X]:=Polynomial.monomial 0 (B 1 0)+Polynomial.monomial 1 (B 1 1+C 1 0-B 0 0)+
    Polynomial.monomial 2 (C 1 1-B 0 1-C 0 0)+Polynomial.monomial 3 (-C 0 1)
  have hp:p=0:=by
    apply Polynomial.zero_of_eval_zero
    intro t
    have hh:=h 0 1 t
    rw [rankTwoGraphChart_det] at hh
    have hz: B 1 0*1^3+(B 1 1+C 1 0-B 0 0)*1^2*t+(C 1 1-B 0 1-C 0 0)*1*t^2-C 0 1*t^3=0:=(mul_eq_zero.mp hh).resolve_left hκ
    simp only [p,Polynomial.eval_add,Polynomial.eval_monomial,one_pow,pow_zero,pow_one,mul_one] at *
    linear_combination hz
  have h0:=congrArg (fun q:K[X]=>q.coeff 0) hp
  have h1:=congrArg (fun q:K[X]=>q.coeff 1) hp
  have h2:=congrArg (fun q:K[X]=>q.coeff 2) hp
  have h3:=congrArg (fun q:K[X]=>q.coeff 3) hp
  have hb10:B 1 0=0:=by simpa [p,Polynomial.coeff_add,Polynomial.coeff_monomial] using h0
  have hc01:C 0 1=0:=by simpa [p,Polynomial.coeff_add,Polynomial.coeff_monomial] using h3
  have hb:B 1 1+C 1 0-B 0 0=0:=by simpa [p,Polynomial.coeff_add,Polynomial.coeff_monomial] using h1
  have hc:C 1 1-B 0 1-C 0 0=0:=by simpa [p,Polynomial.coeff_add,Polynomial.coeff_monomial] using h2
  exact ⟨hb10,hc01,sub_eq_zero.mp hb,by linear_combination hc⟩

def rankTwoGraphShear (B C:Matrix (Fin 2) (Fin 2) K) (κ:K) :
    Matrix (Fin 3) (Fin 3) K := !![1,0,-B 0 1/κ;0,1,C 1 0/κ;0,0,1]

def rankTwoGraphRotate (κ:K) : Matrix (Fin 3) (Fin 3) K :=
  !![0,1,0;-1,0,0;0,0,κ⁻¹]

theorem rankTwoGraphShear_det (B C:Matrix (Fin 2) (Fin 2) K) (κ:K) :
    (rankTwoGraphShear B C κ).det=1 := by simp [rankTwoGraphShear,Matrix.det_fin_three]

theorem rankTwoGraphRotate_det (κ:K) :
    (rankTwoGraphRotate κ).det=κ⁻¹ := by simp [rankTwoGraphRotate,Matrix.det_fin_three]

theorem rankTwoGraphChart_alternating
    (B C:Matrix (Fin 2) (Fin 2) K) (κ:K) (hκ:κ≠0)
    (h:∀ a x y:K,(rankTwoGraphChart B C κ a x y).det=0)
    (a x y:K) :
    rankTwoGraphRotate κ*rankTwoGraphShear B C κ*rankTwoGraphChart B C κ a x y =
      !![0,a+B 0 0*x+C 1 1*y,y;-(a+B 0 0*x+C 1 1*y),0,-x;-y,x,0] := by
  obtain ⟨h10,h01,hB,hC⟩:=rankTwoGraphChart_coeffs B C κ hκ h
  have hB':B 1 1=B 0 0-C 1 0:=by linear_combination hB
  have hC':C 0 0=C 1 1-B 0 1:=by linear_combination -hC
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankTwoGraphRotate,rankTwoGraphShear,rankTwoGraphChart,Matrix.mul_apply,Fin.sum_univ_succ,h10,h01,hB',hC'] <;>
    field_simp [hκ] <;> ring

#print axioms rankTwoGraphChart_coeffs
#print axioms rankTwoGraphChart_alternating
end M3Native
