import PolynomialLowRankFactor
import QuadraticPolynomial
import QuadraticNormalGuard

/-! Three independent normal matrices cannot all evaluate to a rank-one
polynomial bank on the quadratic affine conic. The proof uses the
primitive univariate factorization, dimension two for linear
polynomials, and the actual response determinant guard. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module Polynomial
variable {K:Type*} [Field K] [IsAlgClosed K]

noncomputable def normalQuadraticColumns {J:Type*} (N:J→MatThree K) : Matrix (Fin 3) J (Polynomial K) :=
  fun p j=>quadraticPoly (N j 0 p) (N j 1 p) (N j 2 p)

theorem normalQuadraticColumns_coeff {J:Type*} (N:J→MatThree K) (p:Fin 3) (j:J) (q:Fin 3) :
    (normalQuadraticColumns N p j).coeff q.val=N j q p := by
  fin_cases q <;> simp [normalQuadraticColumns,quadraticPoly,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X]

theorem normalPolynomialScalar_independent
    {J:Type*} [Fintype J] (N:J→MatThree K) (hN:LinearIndependent K N) (u:Fin 3→K[X]) (v:J→K[X])
    (hUV:∀ p j,normalQuadraticColumns N p j=u p*v j) : LinearIndependent K v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hsum:∑ j:J,c j • N j=0 := by
    ext q p
    have he:∑ j:J,c j • normalQuadraticColumns N p j=0 := by
      simp_rw [hUV,Polynomial.smul_eq_C_mul]
      have h:∑ j:J,Polynomial.C (c j)*v j=0:=by simpa only [Polynomial.smul_eq_C_mul] using hc
      have hh:∑ j:J,Polynomial.C (c j)*(u p*v j)=u p*(∑ j:J,Polynomial.C (c j)*v j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hh,h,mul_zero]
    have h:=congrArg (fun z:K[X]=>z.coeff q.val) he
    simpa [Polynomial.finsetSum_coeff,Polynomial.coeff_smul,normalQuadraticColumns_coeff,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using h
  exact Fintype.linearIndependent_iff.mp hN c hsum

theorem three_linear_polynomials_not_independent (v:Fin 3→K[X])
    (hdeg:∀ j,(v j).natDegree≤1) : ¬ LinearIndependent K v := by
  intro hLI
  let w:Fin 3→Fin 2→K:=fun j p=>(v j).coeff p.val
  have hw:LinearIndependent K w := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have hv:∑ j:Fin 3,c j • v j=0 := by
      ext m
      simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_smul,Polynomial.coeff_zero,smul_eq_mul]
      by_cases hm:m<2
      · have h:=congrFun hc ⟨m,hm⟩
        simpa [w,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
      · apply Finset.sum_eq_zero
        intro j _
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have h:=hdeg j;omega),mul_zero]
    exact Fintype.linearIndependent_iff.mp hLI c hv
  have h:=hw.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_fin] at h
  omega

theorem normalQuadraticColumns_not_rankone
    (W:Submodule K (MatThree K)) (F:MatThree K→ₗ[K]Matrix (Fin 2) (Fin 2) K)
    (hF:normalDetGuard W F)
    (N:Fin 3→MatThree K) (hN:LinearIndependent K N) (hNW:∀ j,N j∈W) :
    ¬∀ p q i j,normalQuadraticColumns N p i*normalQuadraticColumns N q j=
      normalQuadraticColumns N p j*normalQuadraticColumns N q i := by
  classical
  intro hminor
  have hM:normalQuadraticColumns N≠0 := by
    intro hz
    have h0:N 0=0 := by
      ext i p
      have h:=normalQuadraticColumns_coeff N p 0 i
      rw [hz,Matrix.zero_apply,Polynomial.coeff_zero] at h
      exact h.symm
    exact hN.ne_zero 0 h0
  obtain ⟨u,c,v,hcu,hUV⟩:=primitive_rankone_matrix_three (normalQuadraticColumns N) hM hminor
  have hLIv:=normalPolynomialScalar_independent N hN u v hUV
  have hu0:∀ p,(u p).natDegree=0 := by
    intro p
    by_contra hp
    have hpu:u p≠0:=by intro he;apply hp;simp [he]
    have hdeg(j:Fin 3):(v j).natDegree≤1 := by
      by_cases hj:v j=0
      · simp [hj]
      · have h:=quadraticPoly_degree_le (N j 0 p) (N j 1 p) (N j 2 p)
        change (normalQuadraticColumns N p j).natDegree≤2 at h
        rw [hUV,Polynomial.natDegree_mul hpu hj] at h
        omega
    exact three_linear_polynomials_not_independent v hdeg hLIv
  let r:Fin 3→K:=fun p=>(u p).coeff 0
  have huC(p:Fin 3):u p=Polynomial.C (r p) := Polynomial.eq_C_of_natDegree_le_zero (by rw [hu0 p])
  have hr:r≠0 := by
    intro hz
    have hu:u=0 := by funext p;rw [huC,show r p=0 from congrFun hz p,Polynomial.C_0];rfl
    rw [hu] at hcu
    simp at hcu
  let a:Fin 3→Fin 3→K:=fun j q=>(v j).coeff q.val
  have houter(j:Fin 3):N j=Matrix.vecMulVec (a j) r := by
    ext q p
    have h:=congrArg (fun z:K[X]=>z.coeff q.val) (hUV p j)
    rw [normalQuadraticColumns_coeff,huC,Polynomial.coeff_C_mul] at h
    simpa [a,Matrix.vecMulVec_apply,mul_comm] using h
  have ha(j:Fin 3):a j≠0:=fun he=>hN.ne_zero j (by rw [houter,he,Matrix.zero_vecMulVec])
  have ha01:a 0∉K∙a 1 := by
    intro hh
    obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp hh
    have hN0:N 0=z • N 1 := by
      rw [houter 0,houter 1,←hz,Matrix.smul_vecMulVec]
    let x:Fin 3→K:=![1,-z,0]
    have hx:∑ j:Fin 3,x j • N j=0 := by
      rw [Fin.sum_univ_three]
      simp [x,hN0]
    have he:=Fintype.linearIndependent_iff.mp hN x hx 0
    simpa [x] using he
  exact normalDetGuard_no_common_right W F hF (a 0) (a 1) r (ha 1) hr ha01
    (houter 0 ▸ hNW 0) (houter 1 ▸ hNW 1)

set_option pp.fullNames true
#print axioms normalQuadraticColumns_coeff
#print axioms normalPolynomialScalar_independent
#print axioms three_linear_polynomials_not_independent
#print axioms normalQuadraticColumns_not_rankone
end M3Integration
