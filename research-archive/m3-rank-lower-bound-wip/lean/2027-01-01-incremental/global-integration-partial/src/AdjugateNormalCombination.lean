import AdjugateKernel
import NormalEvalPolynomialRank

/-! The normal-combination factor of the polynomial adjugate must
have positive degree: a constant relation would annihilate all
three quadratic coefficients of the independent normal matrices. -/
open scoped Matrix BigOperators
namespace M3Integration
open Polynomial
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem adjugate_normal_factor_positive
    (N:Fin 3→MatThree K) (hN:LinearIndependent K N)
    (M:Matrix (Fin 3) (Fin 3) K[X]) (hM:M=(normalQuadraticColumns N).transpose)
    (hdet:M.det=0)
    (g:K[X]) (hg:g≠0) (u v:Fin 3→K[X]) (hu:∃ p,u p≠0) (hv:∃ p,v p≠0)
    (hfac:∀ i j,M.adjugate i j=g*u i*v j) : ∃ j,0<(v j).natDegree := by
  classical
  by_contra! h
  let c:Fin 3→K:=fun j=>(v j).coeff 0
  have hc(j:Fin 3):v j=Polynomial.C (c j):=Polynomial.eq_C_of_natDegree_le_zero (h j)
  have hc0:c≠0 := by
    obtain ⟨j,hj⟩:=hv
    intro hz
    exact hj (by rw [hc,show c j=0 from congrFun hz j,map_zero])
  obtain ⟨i,hi⟩:=hu
  have hA:M.adjugate*M=0 := by rw [Matrix.adjugate_mul,hdet,zero_smul]
  have hrow(p:Fin 3):∑ j:Fin 3,Polynomial.C (c j)*M j p=0 := by
    have hh:=congrFun (congrFun hA i) p
    simp only [Matrix.mul_apply,Matrix.zero_apply,hfac,hc] at hh
    have he:(∑ j:Fin 3,g*u i*Polynomial.C (c j)*M j p)=
        (g*u i)*(∑ j:Fin 3,Polynomial.C (c j)*M j p):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hg hi)
  have hsum:∑ j:Fin 3,c j • N j=0 := by
    ext q p
    have hh:=congrArg (fun z:K[X]=>z.coeff q.val) (hrow p)
    simp only [hM,Matrix.transpose_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
      normalQuadraticColumns_coeff,Polynomial.coeff_zero] at hh
    simpa [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hh
  exact hc0 (funext (Fintype.linearIndependent_iff.mp hN c hsum))

set_option pp.fullNames true
#print axioms adjugate_normal_factor_positive
end M3Integration
