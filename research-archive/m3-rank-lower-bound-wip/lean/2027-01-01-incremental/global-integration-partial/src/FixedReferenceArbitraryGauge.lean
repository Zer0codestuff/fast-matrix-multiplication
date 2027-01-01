import FixedGaugeUFD
import HinvMatrixPolynomial

/-! Projective gauge degree budget needs only fixed reference
vectors with every three independent, not a parametrized conic.
In H4 the passive literal V-row directions already provide these
references. No Bézout or right-conic reparametrization is needed. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Atoms
open scoped Matrix BigOperators
variable {K I X:Type*} [Field K] [Fintype I]

def fixedTriple (a b c:Fin 3→K):Matrix (Fin 3) (Fin 3) K:=fun p j=>![a,b,c] j p

theorem constant_triple_det_unit (a b c:Fin 3→K) (h:(fixedTriple a b c).det≠0):
    ∃z:MvPolynomial X K,((fixedTriple a b c).map MvPolynomial.C).det*z=1 := by
  refine ⟨MvPolynomial.C ((fixedTriple a b c).det)⁻¹,?_⟩
  change ((MvPolynomial.C : K→+* MvPolynomial X K).mapMatrix (fixedTriple a b c)).det*MvPolynomial.C ((fixedTriple a b c).det)⁻¹=1
  rw [←RingHom.map_det,←map_mul,mul_inv_cancel₀ h,map_one]

theorem arbitrary_fixed_triple_common_dvd (a b c:Fin 3→K) (h:(fixedTriple a b c).det≠0)
    (P:Matrix (Fin 3) (Fin 3) (MvPolynomial X K)) (p:MvPolynomial X K)
    (ha:∀i,p∣P.mulVec (fun j=>MvPolynomial.C (a j)) i)
    (hb:∀i,p∣P.mulVec (fun j=>MvPolynomial.C (b j)) i)
    (hc:∀i,p∣P.mulVec (fun j=>MvPolynomial.C (c j)) i):∀i j,p∣P i j := by
  let A:Matrix (Fin 3) (Fin 3) (MvPolynomial X K):=(fixedTriple a b c).map MvPolynomial.C
  obtain ⟨z,hz⟩:=constant_triple_det_unit (X:=X) a b c h
  have hd(i j:Fin 3):p∣(P*A) i j:=by
    fin_cases j
    · exact ha i
    · exact hb i
    · exact hc i
  have hdiv(i j:Fin 3):p∣((P*A)*A.adjugate) i j:=by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum (fun k _=>dvd_mul_of_dvd_left (hd i k) _)
  have he:(P*A)*A.adjugate=A.det • P:=by rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  rw [he] at hdiv
  intro i j
  have h0:=hdiv i j
  change p∣A.det*P i j at h0
  have h1:=dvd_mul_of_dvd_left h0 z
  have h2:(A.det*P i j)*z=P i j:=by rw [mul_comm (A.det),mul_assoc,show A.det*z=1 from hz,mul_one]
  rwa [h2] at h1

theorem arbitrary_fixed_triple_factor_dvd (a b c:Fin 3→K) (h:(fixedTriple a b c).det≠0)
    (P:Matrix (Fin 3) (Fin 3) (MvPolynomial X K)) (s t u:MvPolynomial X K)
    (x y w:Fin 3→MvPolynomial X K)
    (ha:P.mulVec (fun j=>MvPolynomial.C (a j))=s • x)
    (hb:P.mulVec (fun j=>MvPolynomial.C (b j))=t • y)
    (hc:P.mulVec (fun j=>MvPolynomial.C (c j))=u • w):s*t*u∣P.det := by
  let A:Matrix (Fin 3) (Fin 3) (MvPolynomial X K):=(fixedTriple a b c).map MvPolynomial.C
  let B:Matrix (Fin 3) (Fin 3) (MvPolynomial X K):=fun i j=>![x,y,w] j i
  have he(i j:Fin 3):(P*A) i j=(![s,t,u] j)*B i j:=by
    fin_cases j
    · exact congrFun ha i
    · exact congrFun hb i
    · exact congrFun hc i
  have hdet:(P*A).det=(s*t*u)*B.det:=by rw [Matrix.det_fin_three,Matrix.det_fin_three];simp [he];ring
  obtain ⟨z,hz⟩:=constant_triple_det_unit (X:=X) a b c h
  refine ⟨B.det*z,?_⟩
  rw [Matrix.det_mul] at hdet
  calc
    P.det=(P.det*A.det)*z:=by rw [mul_assoc,show A.det*z=1 from hz,mul_one]
    _=_:=by rw [hdet,mul_assoc]

theorem arbitrary_reference_gauge_degree_le_one
    (P:Matrix (Fin 3) (Fin 3) (MvPolynomial X K)) (v:I→Fin 3→K)
    (hTriple:∀ i j k,i≠j→i≠k→j≠k→(fixedTriple (v i) (v j) (v k)).det≠0)
    (q:I→MvPolynomial X K) (f:I→Fin 3→MvPolynomial X K) (d:Nat)
    (hI:7≤Fintype.card I) (hdet:P.det≠0) (hq:∀i,q i≠0) (hf:∀i,f i≠0)
    (hprimitive:∀p:MvPolynomial X K,Irreducible p→¬∀i j,p∣P i j)
    (hform:∀i,P.mulVec (fun j=>MvPolynomial.C (v i j))=q i • f i)
    (hP:∀r c,(P r c).IsHomogeneous d) (hF:∀i r,(f i r).totalDegree≤1):d≤1 := by
  have hthird(i j:I):∃k:I,k≠i∧k≠j:=by
    by_contra hn
    push Not at hn
    have hs:(Finset.univ:Finset I)⊆{i,j}:=by
      intro k _
      exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun h=>Finset.mem_singleton.mpr (hn k h))
    have hc:=(Finset.card_le_card hs).trans (Finset.card_le_two (a:=i) (b:=j))
    rw [Finset.card_univ] at hc
    omega
  have hpair(i j:I)(hij:i≠j):q i*q j∣P.det:=by
    obtain ⟨k,hki,hkj⟩:=hthird i j
    exact dvd_trans (dvd_mul_right _ _) (arbitrary_fixed_triple_factor_dvd _ _ _
      (hTriple i j k hij hki.symm hkj.symm) P (q i) (q j) (q k) (f i) (f j) (f k)
      (hform i) (hform j) (hform k))
  have hdiv(i:I):q i∣P.det:=by
    obtain ⟨j,hji,_⟩:=hthird i i
    exact dvd_trans (dvd_mul_right _ _) (hpair i j hji.symm)
  have hcap(p:MvPolynomial X K)(hp:Irreducible p)(i j k:I)(hij:i≠j)(hik:i≠k)(hjk:j≠k)
      (hi:p∣q i)(hj:p∣q j)(hk:p∣q k):False:=by
    have hh(i:I)(hi:p∣q i)(r:Fin 3):p∣P.mulVec (fun j=>MvPolynomial.C (v i j)) r:=by rw [hform];exact dvd_mul_of_dvd_left hi _
    exact hprimitive p hp (arbitrary_fixed_triple_common_dvd _ _ _ (hTriple i j k hij hik hjk) P p (hh i hi) (hh j hj) (hh k hk))
  have hdeg(i:I):d-1≤(q i).totalDegree:=by
    obtain ⟨r,hr⟩:∃r,f i r≠0:=by by_contra hn;push Not at hn;exact hf i (funext hn)
    let g:=P.mulVec (fun j=>MvPolynomial.C (v i j)) r
    have he:g=q i*f i r:=congrFun (hform i) r
    have hg:g.IsHomogeneous d:=by
      change (∑j:Fin 3,P r j*MvPolynomial.C (v i j)).IsHomogeneous d
      apply MvPolynomial.IsHomogeneous.sum
      intro j hj
      simpa using (hP r j).mul (MvPolynomial.isHomogeneous_C _ _)
    have hg0:g≠0:=by rw [he];exact mul_ne_zero (hq i) hr
    have hdeg:=hg.totalDegree hg0
    rw [he,MvPolynomial.totalDegree_mul_of_isDomain (hq i) hr] at hdeg
    have hfr:=hF i r
    omega
  have hd:P.det.totalDegree≤3*d:=by
    rw [Matrix.det_fin_three]
    have h1:=((hP 0 0).mul (hP 1 1)).mul (hP 2 2)
    have h2:=((hP 0 0).mul (hP 1 2)).mul (hP 2 1)
    have h3:=((hP 0 1).mul (hP 1 0)).mul (hP 2 2)
    have h4:=((hP 0 1).mul (hP 1 2)).mul (hP 2 0)
    have h5:=((hP 0 2).mul (hP 1 0)).mul (hP 2 1)
    have h6:=((hP 0 2).mul (hP 1 1)).mul (hP 2 0)
    have hh:=((((h1.sub h2).sub h3).add h4).add h5).sub h6
    exact hh.totalDegree_le.trans (by omega)
  exact mvFixedGauge_degree_le_one q P.det d hI hdet hq hdiv hpair hcap hdeg hd

set_option pp.fullNames true
#print axioms constant_triple_det_unit
#print axioms arbitrary_fixed_triple_common_dvd
#print axioms arbitrary_fixed_triple_factor_dvd
#print axioms arbitrary_reference_gauge_degree_le_one
end M3Integration
