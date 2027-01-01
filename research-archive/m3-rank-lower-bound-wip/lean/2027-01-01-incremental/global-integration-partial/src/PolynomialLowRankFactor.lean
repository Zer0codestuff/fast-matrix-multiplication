import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose


/-! Elementary Euclidean-domain three-coordinate primitive factorization.
Used to replace constant-rank pencil classification and the rank-one
adjugate root bound by ordinary univariate polynomial algebra. -/
open scoped BigOperators Matrix
namespace M3Integration
section Euclidean
open EuclideanDomain
variable {R : Type*} [EuclideanDomain R] [DecidableEq R]

theorem primitive_three_vector (v:Fin 3→R) (hv:v≠0) :
    ∃ (g:R) (u c:Fin 3→R),g≠0 ∧ (∀ i,v i=g*u i) ∧ (∑ i,c i*u i)=1 := by
  let d:=gcd (v 0) (v 1)
  let g:=gcd d (v 2)
  have hd:∀ i:Fin 3,g∣v i := by
    intro i
    fin_cases i
    · exact dvd_trans (gcd_dvd_left d (v 2)) (gcd_dvd_left _ _)
    · exact dvd_trans (gcd_dvd_left d (v 2)) (gcd_dvd_right _ _)
    · exact gcd_dvd_right _ _
  have hg:g≠0 := by
    intro hz
    apply hv
    funext i
    exact zero_dvd_iff.mp (hz ▸ hd i)
  choose u hu using hd
  let c:Fin 3→R:=![gcdA d (v 2)*gcdA (v 0) (v 1),gcdA d (v 2)*gcdB (v 0) (v 1),gcdB d (v 2)]
  have hc:g=∑ i,c i*v i := by
    rw [Fin.sum_univ_three]
    dsimp [c,g]
    have he:=gcd_eq_gcd_ab (v 0) (v 1)
    change d=v 0*gcdA (v 0) (v 1)+v 1*gcdB (v 0) (v 1) at he
    rw [gcd_eq_gcd_ab d (v 2)]
    -- Keep the Euclidean coefficients fixed while distributing d.
    calc
      d*gcdA d (v 2)+v 2*gcdB d (v 2)=
          (v 0*gcdA (v 0) (v 1)+v 1*gcdB (v 0) (v 1))*gcdA d (v 2)+v 2*gcdB d (v 2) := congrArg (fun x=>x*gcdA d (v 2)+v 2*gcdB d (v 2)) he
      _ = _ := by ring
  refine ⟨g,u,c,hg,hu,?_⟩
  have he:g*(∑ i,c i*u i)=g*1 := by
    rw [Finset.mul_sum,mul_one]
    conv_rhs => rw [hc]
    apply Finset.sum_congr rfl
    intro i _
    rw [hu i]
    ring
  exact mul_left_cancel₀ hg he

theorem primitive_rankone_matrix_three {J:Type*} (M:Matrix (Fin 3) J R) (hM:M≠0)
    (hminor:∀ i k j l,M i j*M k l=M i l*M k j) :
    ∃ (u c:Fin 3→R) (v:J→R),(∑ i,c i*u i)=1 ∧ ∀ i j,M i j=u i*v j := by
  classical
  have hex:∃ j:J,(fun i=>M i j)≠0 := by
    by_contra! h
    apply hM
    ext i j
    exact congrFun (h j) i
  obtain ⟨j0,hj0⟩:=hex
  obtain ⟨g,u,c,hg,hu,hc⟩:=primitive_three_vector (fun i=>M i j0) hj0
  let v:J→R:=fun j=>∑ k,c k*M k j
  refine ⟨u,c,v,hc,?_⟩
  intro i j
  have he(k:Fin 3):M i j*u k=u i*M k j := by
    have hh:=hminor i k j j0
    rw [hu k,hu i] at hh
    apply mul_left_cancel₀ hg
    calc
      g*(M i j*u k)=M i j*(g*u k) := by ring
      _=(g*u i)*M k j := hh
      _=g*(u i*M k j) := by ring
  calc
    M i j=M i j*(∑ k,c k*u k) := by rw [hc,mul_one]
    _=u i*v j := by
      change M i j*(∑ k,c k*u k)=u i*(∑ k,c k*M k j)
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      calc
        M i j*(c k*u k)=c k*(M i j*u k) := by ring
        _=c k*(u i*M k j) := by rw [he k]
        _=u i*(c k*M k j) := by ring

theorem primitive_rankone_matrix_three_square (M:Matrix (Fin 3) (Fin 3) R) (hM:M≠0)
    (hminor:∀ i k j l,M i j*M k l=M i l*M k j) :
    ∃ (g:R) (u c v d:Fin 3→R),g≠0 ∧ (∑ i,c i*u i)=1 ∧ (∑ i,d i*v i)=1 ∧
      ∀ i j,M i j=g*u i*v j := by
  obtain ⟨u,c,y,hcu,hM'⟩:=primitive_rankone_matrix_three M hM hminor
  have hy:y≠0 := by
    intro h
    apply hM
    ext i j
    rw [hM',h,Pi.zero_apply,mul_zero,Matrix.zero_apply]
  obtain ⟨g,v,d,hg,hv,hdv⟩:=primitive_three_vector y hy
  exact ⟨g,u,c,v,d,hg,hcu,hdv,fun i j=>by rw [hM',hv];ring⟩
end Euclidean

section Polynomial
open Polynomial
variable {K:Type*} [Field K]

theorem primitive_polynomial_vector_nonzero_at (u c:Fin 3→K[X]) (h:∑ i,c i*u i=1) (t:K) :
    (fun i=>(u i).eval t)≠0 := by
  intro hz
  have he:=congrArg (Polynomial.evalRingHom t) h
  simp only [map_sum,map_mul,map_one,Polynomial.coe_evalRingHom] at he
  have hc(i:Fin 3):(u i).eval t=0:=congrFun hz i
  simp only [hc,mul_zero,Finset.sum_const_zero] at he
  exact zero_ne_one he

theorem primitive_polynomial_factor_vanish_iff (g:K[X]) (u c v d:Fin 3→K[X])
    (hu:∑ i,c i*u i=1) (hv:∑ i,d i*v i=1) (t:K) :
    (∀ i j:Fin 3,(g*u i*v j).eval t=0)↔g.eval t=0 := by
  constructor
  · intro h
    have hu':∃ i,(u i).eval t≠0 := by
      by_contra! hh
      exact primitive_polynomial_vector_nonzero_at u c hu t (funext hh)
    have hv':∃ j,(v j).eval t≠0 := by
      by_contra! hh
      exact primitive_polynomial_vector_nonzero_at v d hv t (funext hh)
    obtain ⟨i,hi⟩:=hu'
    obtain ⟨j,hj⟩:=hv'
    have he:=h i j
    simp only [Polynomial.eval_mul] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hj)).resolve_right hi
  · intro hg i j
    simp [hg]
theorem polynomial_rankone_degree_budget (g:K[X]) (hg:g≠0) (u v:Fin 3→K[X])
    (D:Nat) (hD:∀ i j,(g*u i*v j).natDegree≤D)
    (i j:Fin 3) (hu:u i≠0) (hv:v j≠0) :
    g.natDegree+(u i).natDegree+(v j).natDegree≤D := by
  have h:=hD i j
  rw [Polynomial.natDegree_mul (mul_ne_zero hg hu) hv,Polynomial.natDegree_mul hg hu] at h
  exact h

/-- No need to define a maximal vector degree: one positive-degree
component from each primitive factor consumes two of the four degrees. -/
theorem adjugate_scalar_degree_le_two (g:K[X]) (hg:g≠0) (u v:Fin 3→K[X])
    (hD:∀ i j,(g*u i*v j).natDegree≤4)
    (hu:∃ i,0<(u i).natDegree) (hv:∃ j,0<(v j).natDegree) : g.natDegree≤2 := by
  obtain ⟨i,hi⟩:=hu
  obtain ⟨j,hj⟩:=hv
  have hu0:u i≠0:=by intro he;simp [he] at hi
  have hv0:v j≠0:=by intro he;simp [he] at hj
  have h:=polynomial_rankone_degree_budget g hg u v 4 hD i j hu0 hv0
  omega

end Polynomial
set_option pp.fullNames true
#print axioms primitive_three_vector
#print axioms primitive_rankone_matrix_three
#print axioms primitive_rankone_matrix_three_square
#print axioms primitive_polynomial_factor_vanish_iff
#print axioms polynomial_rankone_degree_budget
#print axioms adjugate_scalar_degree_le_two
end M3Integration
