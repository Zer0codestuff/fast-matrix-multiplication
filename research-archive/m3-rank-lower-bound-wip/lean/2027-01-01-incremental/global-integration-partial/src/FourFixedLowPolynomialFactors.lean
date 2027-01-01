import HinvPrimitiveRankOne
import HomogeneousFactor
import LinearPolynomialPrime

/-! Projective equality of the two quadratics in the pencil through
four fixed low directions is an exact polynomial cross identity.
A primitive reference pair has uniform degree one or two, and
literal nonzero linear factors match up to scalar and swap. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Atoms
open scoped BigOperators
variable {K X:Type*} [Field K]

theorem nonzero_linear_polynomial_prime (p:MvPolynomial X K)
    (hp:p≠0) (h:p.IsHomogeneous 1):Prime p := by
  exact (totalDegree_one_irreducible p (h.totalDegree hp)).prime

theorem linear_dvd_constant_multiple (a b:MvPolynomial X K)
    (ha:a≠0) (hb:b≠0) (hA:a.IsHomogeneous 1) (hB:b.IsHomogeneous 1) (hdiv:a∣b):
    ∃ c:K,c≠0∧b=MvPolynomial.C c*a := by
  obtain ⟨q,hq⟩:=hdiv
  have hq0:q≠0:=by intro hz;apply hb;rw [hq,hz,mul_zero]
  have he:=hB.totalDegree hb
  rw [hq,totalDegree_mul_of_isDomain ha hq0,hA.totalDegree ha] at he
  have hqdeg:q.totalDegree=0:=by omega
  let c:=q.coeff 0
  have hc:q=MvPolynomial.C c:=(totalDegree_eq_zero_iff_eq_C (p:=q)).mp hqdeg
  exact ⟨c,fun hz=>hq0 (by rw [hc,hz,map_zero]),by rw [hq,hc,mul_comm]⟩

theorem linear_product_matching (a b c d:MvPolynomial X K)
    (ha:a≠0) (hb:b≠0) (hc:c≠0) (hd:d≠0)
    (hA:a.IsHomogeneous 1) (hB:b.IsHomogeneous 1) (hC:c.IsHomogeneous 1) (hD:d.IsHomogeneous 1)
    (u:K) (hu:u≠0) (he:a*b=MvPolynomial.C u*c*d):
    (∃(s t:K),s≠0∧t≠0∧a=MvPolynomial.C s*c∧b=MvPolynomial.C t*d)∨
    (∃(s t:K),s≠0∧t≠0∧a=MvPolynomial.C s*d∧b=MvPolynomial.C t*c) := by
  have hdiv:a∣c*d:=by
    have h:a∣MvPolynomial.C u*(c*d):=by rw [←mul_assoc,←he];exact dvd_mul_right _ _
    exact ((isUnit_iff_ne_zero.mpr hu).map MvPolynomial.C).dvd_mul_left.mp h
  have hp:=nonzero_linear_polynomial_prime a ha hA
  rcases hp.dvd_mul.mp hdiv with hca|hda
  · obtain ⟨r,hr,hcEq⟩:=linear_dvd_constant_multiple a c ha hc hA hC hca
    have haEq:a=MvPolynomial.C r⁻¹*c:=by rw [hcEq,←mul_assoc,←map_mul,inv_mul_cancel₀ hr,map_one,one_mul]
    have hbEq:b=MvPolynomial.C (u*r)*d:=by
      apply mul_left_cancel₀ ha
      rw [he,hcEq,map_mul];ring
    exact Or.inl ⟨r⁻¹,u*r,inv_ne_zero hr,mul_ne_zero hu hr,haEq,hbEq⟩
  · obtain ⟨r,hr,hdEq⟩:=linear_dvd_constant_multiple a d ha hd hA hD hda
    have haEq:a=MvPolynomial.C r⁻¹*d:=by rw [hdEq,←mul_assoc,←map_mul,inv_mul_cancel₀ hr,map_one,one_mul]
    have hbEq:b=MvPolynomial.C (u*r)*c:=by
      apply mul_left_cancel₀ ha
      rw [he,hdEq,map_mul];ring
    exact Or.inr ⟨r⁻¹,u*r,inv_ne_zero hr,mul_ne_zero hu hr,haEq,hbEq⟩

theorem primitive_quadratic_pair
    (a b:MvPolynomial X K) (ha:a≠0) (hb:b≠0)
    (hA:a.IsHomogeneous 2) (hB:b.IsHomogeneous 2)
    (hNonconstant:∀u:K,a≠MvPolynomial.C u*b):
    ∃ (g p q:MvPolynomial X K)(d:Nat),g≠0∧p≠0∧q≠0∧(d=1∨d=2)∧
      p.IsHomogeneous d∧q.IsHomogeneous d∧PrimitiveVector (![p,q]:Fin 2→MvPolynomial X K)∧a=g*p∧b=g*q := by
  let v:Fin 2→MvPolynomial X K:=![a,b]
  have hv:v≠0:=by intro hz;exact ha (congrFun hz 0)
  obtain ⟨g,u,hg,hu,hprim,he⟩:=primitiveVector_extract v hv
  let p:=u 0
  let q:=u 1
  have ep:a=g*p:=he 0
  have eq:b=g*q:=he 1
  have hp:p≠0:=by intro hz;exact ha (by rw [ep,hz,mul_zero])
  have hq:q≠0:=by intro hz;exact hb (by rw [eq,hz,mul_zero])
  have hAp:(g*p).IsHomogeneous 2:=ep ▸ hA
  have hBq:(g*q).IsHomogeneous 2:=eq ▸ hB
  obtain ⟨hg',hp'⟩:=homogeneous_factors hg hp hAp
  obtain ⟨_,hq'⟩:=homogeneous_factors hg hq hBq
  have hpdeg:=hAp.totalDegree (mul_ne_zero hg hp)
  have hqdeg:=hBq.totalDegree (mul_ne_zero hg hq)
  rw [totalDegree_mul_of_isDomain hg hp] at hpdeg
  rw [totalDegree_mul_of_isDomain hg hq] at hqdeg
  have heq:p.totalDegree=q.totalDegree:=by omega
  have hd:p.totalDegree=1∨p.totalDegree=2:=by
    by_contra hn
    have hp0:p.totalDegree=0:=by omega
    have hq0:q.totalDegree=0:=by omega
    have hpC:= (totalDegree_eq_zero_iff_eq_C (p:=p)).mp hp0
    have hqC:= (totalDegree_eq_zero_iff_eq_C (p:=q)).mp hq0
    have hqc:q.coeff 0≠0:=fun hz=>hq (by rw [hqC,hz,map_zero])
    apply hNonconstant (p.coeff 0/q.coeff 0)
    have hc:(p.coeff 0/q.coeff 0)*q.coeff 0=p.coeff 0:=div_mul_cancel₀ _ hqc
    calc
      a=g*p:=ep
      _=g*C (p.coeff 0):=by conv_lhs=>rw [hpC]
      _=g*C ((p.coeff 0/q.coeff 0)*q.coeff 0):=by rw [hc]
      _=C (p.coeff 0/q.coeff 0)*b:=by rw [eq,map_mul,←hqC];ring
  have hprim':![p,q]=u:=by funext j;fin_cases j <;>rfl
  exact ⟨g,p,q,p.totalDegree,hg,hp,hq,hd,hp',heq.symm ▸ hq',by rw [hprim'];exact hprim,ep,eq⟩

set_option pp.fullNames true
#print axioms nonzero_linear_polynomial_prime
#print axioms linear_dvd_constant_multiple
#print axioms linear_product_matching
#print axioms primitive_quadratic_pair
end M3Integration
