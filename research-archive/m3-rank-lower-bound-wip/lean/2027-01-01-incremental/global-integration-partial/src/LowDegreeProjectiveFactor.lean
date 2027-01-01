import HomogeneousGauge
import LinearPolynomialPrime
/-! Remove a common scalar from a fixed-reference literal polynomial
vector of degree at most one. A high vector with two nonproportional
coordinates has an irreducible linear coordinate; a low vector
reduces to a constant vector. No fraction-field division remains. -/
namespace M3Atoms
open MvPolynomial
variable {K X J : Type*} [Field K]

/-- Every nonzero polynomial of total degree zero over a field is a
unit. This is used to separate the constant-coordinate case. -/
theorem nonzero_totalDegree_zero_isUnit {f : MvPolynomial X K}
    (hf : f≠0) (hd : f.totalDegree=0) : IsUnit f := by
  have he := (totalDegree_eq_zero_iff_eq_C (p := f)).mp hd
  have hc : f.coeff 0≠0 := by intro hz; exact hf (by rw [he,hz,map_zero])
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hc).map C

/-- Two pointwise-projectively equal nonzero polynomial vectors,
one of component degree at most one, admit a scalar polynomial
factorization of the other with a nonzero small-degree vector.
The statement needs only cross equations, not a preselected
rational-function scalar. -/
theorem low_degree_projective_factor
    (f g : J→MvPolynomial X K) (hf : f≠0) (hg : g≠0)
    (hdeg : ∀ j,(f j).totalDegree≤1)
    (hcross : ∀ i j,f i*g j=g i*f j) :
    ∃ q : MvPolynomial X K,∃ F : J→MvPolynomial X K,
      q≠0∧F≠0∧(∀ i,(F i).totalDegree≤1)∧g=q • F := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,f i≠0 := by
    by_contra hn
    push Not at hn
    exact hf (funext hn)
  have hgi : g i≠0 := by
    intro hz
    apply hg
    funext j
    have hh := hcross i j
    rw [hz,zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hi
  by_cases hall : ∀ j,f i∣f j
  · choose u hu using hall
    have he (j : J) : g j=g i*u j := by
      apply mul_left_cancel₀ hi
      rw [hcross i j,hu j]
      ring
    have hu0 : u i=1 := by
      apply mul_left_cancel₀ hi
      exact (hu i).symm.trans (mul_one _).symm
    refine ⟨g i,u,hgi,?_,?_,funext he⟩
    · intro hz
      have hh := congrFun hz i
      rw [hu0] at hh
      exact one_ne_zero hh
    · intro j
      by_cases hj : u j=0
      · simp [hj]
      · have hh := hdeg j
        rw [hu j,totalDegree_mul_of_isDomain hi hj] at hh
        omega
  · push Not at hall
    obtain ⟨j,hj⟩ := hall
    have hfi1 : (f i).totalDegree=1 := by
      have h := hdeg i
      by_contra hn
      have h0 : (f i).totalDegree=0 := by omega
      exact hj (dvd_trans (isUnit_iff_dvd_one.mp (nonzero_totalDegree_zero_isUnit hi h0)) (one_dvd _))
    have hirr : Irreducible (f i) := M3Integration.totalDegree_one_irreducible (f i) hfi1
    have hdvd : f i∣g i := by
      have h : f i∣g i*f j := ⟨g j,(hcross i j).symm⟩
      exact (hirr.prime.dvd_mul.mp h).resolve_right hj
    obtain ⟨q,hq⟩ := hdvd
    have hq0 : q≠0 := by intro hz; exact hgi (by rw [hq,hz,mul_zero])
    refine ⟨q,f,hq0,hf,hdeg,?_⟩
    funext j
    apply mul_left_cancel₀ hi
    rw [hcross i j,hq]
    change f i*q*f j=f i*(q*f j)
    ring

/-- The nonzero determinant of a polynomial gauge prevents any
constant conic reference image from vanishing identically. -/
theorem conicRingPoint_image_ne_zero
    {R : Type*} [CommRing R] (φ : K→+*R)
    (P : Matrix (Fin 3) (Fin 3) R) (hdet : P.det≠0) (t : K) :
    P.mulVec (conicRingPoint φ t)≠0 := by
  intro hz
  have he : P.adjugate.mulVec (P.mulVec (conicRingPoint φ t))=0 := by rw [hz,Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at he
  have h0 := congrFun he 0
  apply hdet
  simpa [conicRingPoint] using h0

/-- Fixed reference axes with prescribed low-degree literal
polynomial representatives force a primitive homogeneous gauge to
have degree at most one. The scalar-factor hypothesis is derived
from projective agreement, not assumed. -/
theorem homogeneousGauge_degree_le_one_of_projective
    {I : Type*} [Fintype I]
    (P : Matrix (Fin 3) (Fin 3) (MvPolynomial X K))
    (t : I→K) (ht : Function.Injective t)
    (F : I→Fin 3→MvPolynomial X K) (h : ℕ)
    (hI : 7≤Fintype.card I) (hdet : P.det≠0)
    (hF0 : ∀ i,F i≠0)
    (hprimitive : ∀ p : MvPolynomial X K,Irreducible p→¬∀ i j,p∣P i j)
    (hP : ∀ r c,(P r c).IsHomogeneous h) (hF : ∀ i r,(F i r).totalDegree≤1)
    (hcross : ∀ i r s,F i r*(P.mulVec (conicRingPoint MvPolynomial.C (t i))) s=
      (P.mulVec (conicRingPoint MvPolynomial.C (t i))) r*F i s) : h≤1 := by
  classical
  have he (i : I) := low_degree_projective_factor (F i)
    (P.mulVec (conicRingPoint MvPolynomial.C (t i))) (hF0 i) (conicRingPoint_image_ne_zero MvPolynomial.C P hdet (t i)) (hF i) (hcross i)
  choose q f hq hf hdeg hform using he
  exact homogeneousGauge_degree_le_one P t ht q f h hI hdet hq hf hprimitive hform hP hdeg

#print axioms nonzero_totalDegree_zero_isUnit
#print axioms low_degree_projective_factor
#print axioms homogeneousGauge_degree_le_one_of_projective
end M3Atoms
