import NormalEvalPencil
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The two coefficient vectors of a primitive linear polynomial
vector are independent. Multiplication by any nonzero linear scalar
polynomial preserves their common two-dimensional image. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module Polynomial
variable {K:Type*} [Field K]

def polynomialCoefficientVector (u:Fin 3→K[X]) (k:Nat):Fin 3→K:=fun p=>(u p).coeff k

theorem primitive_linear_vector_basis (u c:Fin 3→K[X])
    (hu:∑ p,c p*u p=1) (hd:∀ p,(u p).natDegree≤1)
    (hp:∃ p,(u p).natDegree=1) :
    polynomialCoefficientVector u 1≠0 ∧ polynomialCoefficientVector u 0∉K∙polynomialCoefficientVector u 1 := by
  obtain ⟨p,hp⟩:=hp
  have h1:polynomialCoefficientVector u 1≠0 := by
    intro hz
    have hh:=congrFun hz p
    have hne:(u p).coeff (u p).natDegree≠0:=by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h;simp [h] at hp)
    rw [hp] at hne
    exact hne hh
  refine ⟨h1,?_⟩
  intro he
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp he
  apply primitive_polynomial_vector_nonzero_at u c hu (-a)
  funext q
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one (hd q)]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  have h:=congrFun ha q
  change a*(u q).coeff 1=(u q).coeff 0 at h
  rw [←h]
  change _=0
  ring

theorem quadratic_product_coefficients (u:Fin 3→K[X]) (f:K[X])
    (hu:∀ p,(u p).natDegree≤1) (hf:f.natDegree≤1)
    (N:MatThree K) (hN:∀ p,quadraticPoly (N 0 p) (N 1 p) (N 2 p)=u p*f) :
    (fun p=>N 0 p)=f.coeff 0 • polynomialCoefficientVector u 0 ∧
    (fun p=>N 1 p)=f.coeff 1 • polynomialCoefficientVector u 0+f.coeff 0 • polynomialCoefficientVector u 1 ∧
    (fun p=>N 2 p)=f.coeff 1 • polynomialCoefficientVector u 1 := by
  have he(p:Fin 3):(u p)*f=C ((u p).coeff 0*f.coeff 0)+
      C ((u p).coeff 0*f.coeff 1+(u p).coeff 1*f.coeff 0)*X+
      C ((u p).coeff 1*f.coeff 1)*X^2 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one (hu p),Polynomial.eq_X_add_C_of_natDegree_le_one hf]
    simp only [map_add,map_mul]
    ring
  constructor
  · funext p
    have h:=congrArg (fun z:K[X]=>z.coeff 0) ((hN p).trans (he p))
    simp only [quadraticPoly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] at h
    simpa [polynomialCoefficientVector,Pi.smul_apply,smul_eq_mul,Pi.add_apply,add_comm,mul_comm] using h
  constructor
  · funext p
    have h:=congrArg (fun z:K[X]=>z.coeff 1) ((hN p).trans (he p))
    simp only [quadraticPoly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] at h
    simpa [polynomialCoefficientVector,Pi.smul_apply,smul_eq_mul,Pi.add_apply,add_comm,mul_comm] using h
  · funext p
    have h:=congrArg (fun z:K[X]=>z.coeff 2) ((hN p).trans (he p))
    simp only [quadraticPoly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] at h
    simpa [polynomialCoefficientVector,Pi.smul_apply,smul_eq_mul,Pi.add_apply,add_comm,mul_comm] using h

theorem primitive_linear_product_image
    (u c:Fin 3→K[X]) (hu:∑ p,c p*u p=1)
    (hd:∀ p,(u p).natDegree≤1) (hp:∃ p,(u p).natDegree=1)
    (f:K[X]) (hf:f.natDegree≤1) (hf0:f≠0)
    (N:MatThree K) (hN:∀ p,quadraticPoly (N 0 p) (N 1 p) (N 2 p)=u p*f) :
    N.transpose.mulVecLin.range=(K∙polynomialCoefficientVector u 0)⊔(K∙polynomialCoefficientVector u 1) ∧
    Module.finrank K ↥((K∙polynomialCoefficientVector u 0)⊔(K∙polynomialCoefficientVector u 1))=2 := by
  classical
  let a:=polynomialCoefficientVector u 0
  let b:=polynomialCoefficientVector u 1
  let H:Submodule K (Fin 3→K):=(K∙a)⊔(K∙b)
  obtain ⟨hb,ha⟩:=primitive_linear_vector_basis u c hu hd hp
  change b≠0 at hb
  change a∉K∙b at ha
  have ha0:a≠0:=fun he=>ha (by rw [he];exact Submodule.zero_mem _)
  have hH:Module.finrank K H=2 := by
    have hi:(K∙a⊓K∙b)=⊥ := by
      by_contra hn
      obtain ⟨z,hz,hz0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
      obtain ⟨x,hx⟩:=Submodule.mem_span_singleton.mp hz.1
      have hx0:x≠0:=by intro he;rw [he,zero_smul] at hx;exact hz0 hx.symm
      apply ha
      have he:a=x⁻¹ • z := by rw [←hx,smul_smul,inv_mul_cancel₀ hx0,one_smul]
      rw [he]
      exact Submodule.smul_mem _ _ hz.2
    have h:=Submodule.finrank_sup_add_finrank_inf_eq (K∙a) (K∙b)
    rw [hi,finrank_bot,finrank_span_singleton ha0,finrank_span_singleton hb] at h
    change Module.finrank K H=2
    omega
  obtain ⟨h0,h1,h2⟩:=quadratic_product_coefficients u f hd hf N hN
  let R:=N.transpose.mulVecLin.range
  have hcol(j:Fin 3):(fun p=>N j p)∈R := by
    refine ⟨Pi.single j 1,?_⟩
    funext p;simp [Matrix.mulVec,Matrix.transpose_apply,dotProduct]
  have hRH:R≤H := by
    change N.transpose.mulVecLin.range≤H
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    change (fun p=>N j p)∈H
    have haH:a∈H:=(show K∙a≤H from le_sup_left) (Submodule.mem_span_singleton_self _)
    have hbH:b∈H:=(show K∙b≤H from le_sup_right) (Submodule.mem_span_singleton_self _)
    fin_cases j
    · change (fun p=>N 0 p)∈H;rw [h0];exact H.smul_mem _ haH
    · change (fun p=>N 1 p)∈H;rw [h1];exact H.add_mem (H.smul_mem _ haH) (H.smul_mem _ hbH)
    · change (fun p=>N 2 p)∈H;rw [h2];exact H.smul_mem _ hbH
  have hab:a∈R ∧ b∈R := by
    by_cases h:f.coeff 1=0
    · have h00:f.coeff 0≠0:=by
        intro he
        apply hf0
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one hf,h,he,map_zero,zero_mul,zero_add]
      have hA:=hcol 0
      have hB:=hcol 1
      rw [h0] at hA
      rw [h1,h,zero_smul,zero_add] at hB
      exact ⟨(R.smul_mem_iff h00).mp hA,(R.smul_mem_iff h00).mp hB⟩
    · have hB:=hcol 2
      rw [h2] at hB
      have hBR:b∈R:=(R.smul_mem_iff h).mp hB
      have hA:=hcol 1
      rw [h1] at hA
      have hC:=R.sub_mem hA (R.smul_mem (f.coeff 0) hBR)
      rw [add_sub_cancel_right] at hC
      exact ⟨(R.smul_mem_iff h).mp hC,hBR⟩
  have hHR:H≤R:=sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hab.1) ((Submodule.span_singleton_le_iff_mem _ _).mpr hab.2)
  exact ⟨le_antisymm hRH hHR,hH⟩

set_option pp.fullNames true
#print axioms primitive_linear_vector_basis
#print axioms quadratic_product_coefficients
#print axioms primitive_linear_product_image
end M3Integration
