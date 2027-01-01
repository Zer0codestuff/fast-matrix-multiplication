import NormalEvalPolynomialRank

/-! Primitive factor degrees for an evaluation-dependent normal
pencil. No Kronecker or matrix-space classification. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module Polynomial
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem two_constant_polynomials_not_independent (v:Fin 2→K[X])
    (hdeg:∀ j,(v j).natDegree=0) : ¬ LinearIndependent K v := by
  intro hLI
  have he(j:Fin 2):v j=Polynomial.C ((v j).coeff 0):=
    Polynomial.eq_C_of_natDegree_le_zero (by rw [hdeg j])
  let c:Fin 2→K:=![(v 1).coeff 0,-(v 0).coeff 0]
  have hz:∑ j:Fin 2,c j • v j=0:=by
    rw [Fin.sum_univ_two,he 0,he 1]
    simp only [c,Matrix.cons_val_zero,Matrix.cons_val_one,Polynomial.smul_eq_C_mul,←map_mul,←map_add]
    rw [show (v 1).coeff 0*(v 0).coeff 0+-(v 0).coeff 0*(v 1).coeff 0=0 by ring,map_zero]
  have h0:=Fintype.linearIndependent_iff.mp hLI c hz 0
  have he1:(v 1).coeff 0=0:=h0
  exact hLI.ne_zero 1 (by rw [he 1,he1,map_zero])

theorem normalPencil_primitive_linear
    (W:Submodule K (MatThree K)) (F:MatThree K→ₗ[K]Matrix (Fin 2) (Fin 2) K)
    (hF:normalDetGuard W F)
    (N:Fin 2→MatThree K) (hN:LinearIndependent K N) (hNW:∀ j,N j∈W)
    (hminor:∀ p q i j,normalQuadraticColumns N p i*normalQuadraticColumns N q j=
      normalQuadraticColumns N p j*normalQuadraticColumns N q i) :
    ∃ (u c:Fin 3→K[X]) (v:Fin 2→K[X]),
      (∑ i,c i*u i=1) ∧ (∀ p j,normalQuadraticColumns N p j=u p*v j) ∧
      (∀ p,(u p).natDegree≤1) ∧ (∃ p,(u p).natDegree=1) ∧
      (∀ j,(v j).natDegree≤1) ∧ LinearIndependent K v := by
  classical
  have hM:normalQuadraticColumns N≠0 := by
    intro hz
    have h0:N 0=0 := by
      ext q p
      have h:=normalQuadraticColumns_coeff N p 0 q
      rw [hz,Matrix.zero_apply,Polynomial.coeff_zero] at h
      exact h.symm
    exact hN.ne_zero 0 h0
  obtain ⟨u,c,v,hcu,hUV⟩:=primitive_rankone_matrix_three (normalQuadraticColumns N) hM hminor
  have hLIv:=normalPolynomialScalar_independent N hN u v hUV
  have hdegU(p:Fin 3):(u p).natDegree≤1 := by
    by_contra! h
    have hp:u p≠0:=by intro he;simp [he] at h
    have hz(j:Fin 2):(v j).natDegree=0 := by
      have hd:=quadraticPoly_degree_le (N j 0 p) (N j 1 p) (N j 2 p)
      change (normalQuadraticColumns N p j).natDegree≤2 at hd
      rw [hUV,Polynomial.natDegree_mul hp (hLIv.ne_zero j)] at hd
      omega
    exact two_constant_polynomials_not_independent v hz hLIv
  have hpos:∃ p,(u p).natDegree=1 := by
    by_contra! hn
    have hu0(p:Fin 3):(u p).natDegree=0:=by have h:=hdegU p;have hh:=hn p;omega
    let r:Fin 3→K:=fun p=>(u p).coeff 0
    have huC(p:Fin 3):u p=Polynomial.C (r p) := Polynomial.eq_C_of_natDegree_le_zero (by rw [hu0 p])
    have hr:r≠0 := by
      intro hz
      have hu:u=0 := by funext p;rw [huC,show r p=0 from congrFun hz p,Polynomial.C_0];rfl
      rw [hu] at hcu
      simp at hcu
    let a:Fin 2→Fin 3→K:=fun j q=>(v j).coeff q.val
    have houter(j:Fin 2):N j=Matrix.vecMulVec (a j) r := by
      ext q p
      have h:=congrArg (fun z:K[X]=>z.coeff q.val) (hUV p j)
      rw [normalQuadraticColumns_coeff,huC,Polynomial.coeff_C_mul] at h
      simpa [a,Matrix.vecMulVec_apply,mul_comm] using h
    have ha(j:Fin 2):a j≠0:=fun he=>hN.ne_zero j (by rw [houter,he,Matrix.zero_vecMulVec])
    have ha01:a 0∉K∙a 1 := by
      intro hh
      obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp hh
      have hN0:N 0=z • N 1 := by
        rw [houter 0,houter 1,←hz,Matrix.smul_vecMulVec]
      let k:Fin 2→K:=![1,-z]
      have hx:∑ j:Fin 2,k j • N j=0 := by rw [Fin.sum_univ_two];simp [k,hN0]
      have he:=Fintype.linearIndependent_iff.mp hN k hx 0
      simpa [k] using he
    exact normalDetGuard_no_common_right W F hF (a 0) (a 1) r (ha 1) hr ha01
      (houter 0 ▸ hNW 0) (houter 1 ▸ hNW 1)
  obtain ⟨p,hp⟩:=hpos
  have hp0:u p≠0:=by intro h;simp [h] at hp
  have hdegV(j:Fin 2):(v j).natDegree≤1 := by
    have hd:=quadraticPoly_degree_le (N j 0 p) (N j 1 p) (N j 2 p)
    change (normalQuadraticColumns N p j).natDegree≤2 at hd
    rw [hUV,Polynomial.natDegree_mul hp0 (hLIv.ne_zero j),hp] at hd
    omega
  exact ⟨u,c,v,hcu,hUV,hdegU,⟨p,hp⟩,hdegV,hLIv⟩

set_option pp.fullNames true
#print axioms two_constant_polynomials_not_independent
#print axioms normalPencil_primitive_linear
end M3Integration
