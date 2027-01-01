import FixedGaugeUFD
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Adjugate
/-! The fixed-reference degree argument directly in the homogeneous
source polynomial ring. Three distinct Veronese references form a
constant invertible matrix; its adjugate makes primitive-factor
exclusion purely divisibility-theoretic in every characteristic. -/
open scoped BigOperators Matrix
namespace M3Atoms
variable {K R I : Type*} [Field K] [CommRing R] [Fintype I]

def conicRingPoint (φ : K→+*R) (t : K) : Fin 3→R := ![1,φ t,φ (t^2)]

def conicRingTriple (φ : K→+*R) (a b c : K) : Matrix (Fin 3) (Fin 3) R :=
  fun i j=>conicRingPoint φ (![a,b,c] j) i

theorem conicRingTriple_det (φ : K→+*R) (a b c : K) :
    (conicRingTriple φ a b c).det=φ ((b-a)*(c-a)*(c-b)) := by
  rw [Matrix.det_fin_three]
  simp [conicRingTriple,conicRingPoint,map_sub,map_mul,map_pow]
  ring

/-- The nonzero determinant of a constant triple cancels using the
explicit field inverse, with no matrix-inverse API assumption. -/
theorem conicRingTriple_det_inv (φ : K→+*R) (a b c : K)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ∃ z : R,(conicRingTriple φ a b c).det*z=1 := by
  let d := (b-a)*(c-a)*(c-b)
  have hd : d≠0 := mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm)) (sub_ne_zero.mpr hbc.symm)
  refine ⟨φ d⁻¹,?_⟩
  rw [conicRingTriple_det,← map_mul,mul_inv_cancel₀ hd,map_one]

/-- A common divisor of the images of three distinct fixed conic
axes is a divisor of every gauge entry. -/
theorem conicRingTriple_common_dvd
    (φ : K→+*R) (a b c : K) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (P : Matrix (Fin 3) (Fin 3) R) (p : R)
    (ha : ∀ i,p ∣ P.mulVec (conicRingPoint φ a) i)
    (hb : ∀ i,p ∣ P.mulVec (conicRingPoint φ b) i)
    (hc : ∀ i,p ∣ P.mulVec (conicRingPoint φ c) i) :
    ∀ i j,p∣P i j := by
  let A := conicRingTriple φ a b c
  obtain ⟨z,hz⟩ := conicRingTriple_det_inv φ a b c hab hac hbc
  have hd (i j : Fin 3) : p∣(P*A) i j := by
    fin_cases j
    · exact ha i
    · exact hb i
    · exact hc i
  have hdiv (i j : Fin 3) : p∣((P*A)*A.adjugate) i j := by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum (fun k _=>dvd_mul_of_dvd_left (hd i k) _)
  intro i j
  have he : (P*A)*A.adjugate=A.det • P := by
    rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  rw [he] at hdiv
  have h0 := hdiv i j
  change p∣A.det*P i j at h0
  have h1 := dvd_mul_of_dvd_left h0 z
  have h2 : (A.det*P i j)*z=P i j := by
    rw [mul_comm (A.det) _,mul_assoc]
    change P i j*((conicRingTriple φ a b c).det*z)=_
    rw [hz,mul_one]
  rwa [h2] at h1

/-- The literal matrix factorization at three axes gives the product
of their scalar factors as a determinant divisor. -/
theorem conicRingTriple_factor_dvd
    (φ : K→+*R) (a b c : K) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (P : Matrix (Fin 3) (Fin 3) R) (s t u : R) (x y w : Fin 3→R)
    (ha : P.mulVec (conicRingPoint φ a)=s • x)
    (hb : P.mulVec (conicRingPoint φ b)=t • y)
    (hc : P.mulVec (conicRingPoint φ c)=u • w) :
    s*t*u∣P.det := by
  let A := conicRingTriple φ a b c
  let B : Matrix (Fin 3) (Fin 3) R := fun i j=>![x,y,w] j i
  have he (i j : Fin 3) : (P*A) i j=(![s,t,u] j)*B i j := by
    fin_cases j
    · exact congrFun ha i
    · exact congrFun hb i
    · exact congrFun hc i
  have hdet : (P*A).det=(s*t*u)*B.det := by
    rw [Matrix.det_fin_three,Matrix.det_fin_three]
    simp [he]
    ring
  obtain ⟨z,hz⟩ := conicRingTriple_det_inv φ a b c hab hac hbc
  refine ⟨B.det*z,?_⟩
  rw [Matrix.det_mul] at hdet
  calc
    P.det=(P.det*A.det)*z := by rw [mul_assoc,show A.det*z=1 from hz,mul_one]
    _ = _ := by rw [hdet,mul_assoc]

/-- Actual multivariate homogeneous gauge degree bound. Primitivity
means no irreducible polynomial divides every matrix entry. Each
literal image is a nonzero polynomial vector of degree at most one,
times its scalar polynomial. No affine chart, generic-line avoidance,
or algebraic geometry is used in this theorem. -/
theorem homogeneousGauge_degree_le_one
    {X : Type*}
    (P : Matrix (Fin 3) (Fin 3) (MvPolynomial X K))
    (t : I→K) (ht : Function.Injective t)
    (q : I→MvPolynomial X K) (F : I→Fin 3→MvPolynomial X K) (h : ℕ)
    (hI : 7≤Fintype.card I) (hdet : P.det≠0) (hq : ∀ i,q i≠0)
    (hnz : ∀ i,F i≠0)
    (hprimitive : ∀ p : MvPolynomial X K,Irreducible p→¬∀ i j,p∣P i j)
    (hform : ∀ i,P.mulVec (conicRingPoint MvPolynomial.C (t i))=q i • F i)
    (hP : ∀ r c,(P r c).IsHomogeneous h) (hF : ∀ i r,(F i r).totalDegree≤1) :
    h≤1 := by
  classical
  have hthird (i j : I) : ∃ k : I,k≠i∧k≠j := by
    by_contra hn
    push Not at hn
    have hs : (Finset.univ : Finset I)⊆{i,j} := by
      intro k _
      exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun h=>Finset.mem_singleton.mpr (hn k h))
    have hc := (Finset.card_le_card hs).trans (Finset.card_le_two (a := i) (b := j))
    rw [Finset.card_univ] at hc
    omega
  have hpair (i j : I) (hij : i≠j) : q i*q j∣P.det := by
    obtain ⟨k,hki,hkj⟩ := hthird i j
    exact dvd_trans (dvd_mul_right _ _)
      (conicRingTriple_factor_dvd MvPolynomial.C (t i) (t j) (t k)
        (fun h=>hij (ht h)) (fun h=>hki (ht h).symm) (fun h=>hkj (ht h).symm)
        P (q i) (q j) (q k) (F i) (F j) (F k) (hform i) (hform j) (hform k))
  have hdiv (i : I) : q i∣P.det := by
    obtain ⟨j,hji,_⟩ := hthird i i
    exact dvd_trans (dvd_mul_right _ _) (hpair i j hji.symm)
  have hcap (p : MvPolynomial X K) (hp : Irreducible p)
      (i j k : I) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
      (hi : p∣q i) (hj : p∣q j) (hk : p∣q k) : False := by
    have hh (i : I) (hi : p∣q i) (r : Fin 3) : p∣P.mulVec (conicRingPoint MvPolynomial.C (t i)) r := by
      rw [hform]
      exact dvd_mul_of_dvd_left hi _
    exact hprimitive p hp (conicRingTriple_common_dvd MvPolynomial.C (t i) (t j) (t k)
      (fun h=>hij (ht h)) (fun h=>hik (ht h)) (fun h=>hjk (ht h))
      P p (hh i hi) (hh j hj) (hh k hk))
  have hdeg (i : I) : h-1≤(q i).totalDegree := by
    obtain ⟨r,hr⟩ : ∃ r,F i r≠0 := by
      by_contra hn; push Not at hn; exact hnz i (funext hn)
    let g := P.mulVec (conicRingPoint MvPolynomial.C (t i)) r
    have he : g=q i*F i r := congrFun (hform i) r
    have hg : g.IsHomogeneous h := by
      change (∑ j,P r j*conicRingPoint MvPolynomial.C (t i) j).IsHomogeneous h
      apply MvPolynomial.IsHomogeneous.sum
      intro j _
      have hv : (conicRingPoint MvPolynomial.C (t i) j : MvPolynomial X K).IsHomogeneous 0 := by
        fin_cases j
        · exact MvPolynomial.isHomogeneous_one _ _
        · exact MvPolynomial.isHomogeneous_C _ _
        · exact MvPolynomial.isHomogeneous_C _ _
      simpa using (hP r j).mul hv
    have hg0 : g≠0 := by rw [he]; exact mul_ne_zero (hq i) hr
    have hd := hg.totalDegree hg0
    rw [he,MvPolynomial.totalDegree_mul_of_isDomain (hq i) hr] at hd
    have hfr := hF i r
    omega
  have hd : P.det.totalDegree≤3*h := by
    rw [Matrix.det_fin_three]
    have hm (r s t a b c : Fin 3) : (P r a*P s b*P t c).totalDegree≤3*h := by
      have hh := MvPolynomial.totalDegree_mul (P r a*P s b) (P t c)
      have h0 := MvPolynomial.totalDegree_mul (P r a) (P s b)
      have h1 := (hP r a).totalDegree_le
      have h2 := (hP s b).totalDegree_le
      have h3 := (hP t c).totalDegree_le
      omega
    have hadd {a b : MvPolynomial X K} (ha : a.totalDegree≤3*h) (hb : b.totalDegree≤3*h) :
        (a+b).totalDegree≤3*h := (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb)
    have hsub {a b : MvPolynomial X K} (ha : a.totalDegree≤3*h) (hb : b.totalDegree≤3*h) :
        (a-b).totalDegree≤3*h := (MvPolynomial.totalDegree_sub _ _).trans (max_le ha hb)
    exact hsub (hadd (hadd (hsub (hsub (hm 0 1 2 0 1 2) (hm 0 1 2 0 2 1))
      (hm 0 1 2 1 0 2)) (hm 0 1 2 1 2 0)) (hm 0 1 2 2 0 1)) (hm 0 1 2 2 1 0)
  exact mvFixedGauge_degree_le_one q P.det h hI hdet hq hdiv hpair hcap hdeg hd

#print axioms conicRingTriple_det
#print axioms conicRingTriple_common_dvd
#print axioms conicRingTriple_factor_dvd
#print axioms homogeneousGauge_degree_le_one
end M3Atoms
