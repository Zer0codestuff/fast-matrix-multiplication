import ArbitraryPrimitiveGauge
import HinvSymbolicScalarMatrix
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Projectively equal degree-one reference vectors admit a
primitive polynomial representative by UFD extraction. The full
gauge degree bound no longer needs fixed conic parameters. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Atoms
open scoped Matrix BigOperators
variable {K X I:Type*} [Field K] [Fintype I]

theorem arbitrary_reference_vector_nonzero (P:Matrix (Fin 3) (Fin 3) (MvPolynomial X K))
    (hP:P.det≠0) (v:Fin 3→K) (hv:v≠0):P.mulVec (fun j=>MvPolynomial.C (v j))≠0 := by
  intro hz
  have hh:=congrArg (fun x:Fin 3→MvPolynomial X K=>P.adjugate.mulVec x) hz
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  have hv0:(fun j=>MvPolynomial.C (v j):Fin 3→MvPolynomial X K)≠0:=by
    intro h
    apply hv
    funext j
    exact MvPolynomial.C_injective X K (by simpa only [Pi.zero_apply,map_zero] using congrFun h j)
  exact hv0 ((smul_eq_zero.mp hh).resolve_left hP)

theorem primitive_low_degree_projective_factor
    (f g:Fin 3→MvPolynomial X K) (hf:f≠0) (hg:g≠0)
    (hdeg:∀j,(f j).totalDegree≤1)
    (hcross:∀i j,f i*g j=g i*f j):
    ∃ (q:MvPolynomial X K)(p:Fin 3→MvPolynomial X K),q≠0∧p≠0∧
      (∀j,(p j).totalDegree≤1)∧g=q • p := by
  obtain ⟨a,p,ha,hp,hprim,he⟩:=primitiveVector_extract f hf
  have hcross':∀i j,p i*g j=p j*g i:=by
    intro i j
    apply mul_left_cancel₀ ha
    have hh:=hcross i j
    rw [he,he] at hh
    calc
      a*(p i*g j)=(a*p i)*g j:=by ring
      _=g i*(a*p j):=hh
      _=a*(p j*g i):=by ring
  obtain ⟨q,hq⟩:=primitiveVector_proportional p g hp hprim hcross'
  have hq0:q≠0:=by intro hz;apply hg;funext j;simp [hq j,hz]
  refine ⟨q,p,hq0,hp,?_,funext hq⟩
  intro j
  by_cases hj:p j=0
  · simp [hj]
  · have hh:=hdeg j
    rw [he,totalDegree_mul_of_isDomain ha hj] at hh
    omega

theorem arbitrary_reference_projective_degree_le_one
    (P:Matrix (Fin 3) (Fin 3) (MvPolynomial X K)) (v:I→Fin 3→K)
    (hTriple:∀ i j k,i≠j→i≠k→j≠k→(fixedTriple (v i) (v j) (v k)).det≠0)
    (hv:∀i,v i≠0) (f:I→Fin 3→MvPolynomial X K) (d:Nat)
    (hI:7≤Fintype.card I) (hDet:P.det≠0) (hf:∀i,f i≠0)
    (hprimitive:∀p:MvPolynomial X K,Irreducible p→¬∀i j,p∣P i j)
    (hP:∀r c,(P r c).IsHomogeneous d) (hF:∀i r,(f i r).totalDegree≤1)
    (hcross:∀i r s,f i r*(P.mulVec (fun j=>MvPolynomial.C (v i j))) s=
      (P.mulVec (fun j=>MvPolynomial.C (v i j))) r*f i s):d≤1 := by
  have he(i:I):=primitive_low_degree_projective_factor (f i) _ (hf i)
    (arbitrary_reference_vector_nonzero P hDet (v i) (hv i)) (hF i) (hcross i)
  choose q p hq hp hdeg hform using he
  exact arbitrary_reference_gauge_degree_le_one P v hTriple q p d hI hDet hq hp hprimitive hform hP hdeg

set_option pp.fullNames true
#print axioms arbitrary_reference_vector_nonzero
#print axioms primitive_low_degree_projective_factor
#print axioms arbitrary_reference_projective_degree_le_one
end M3Integration
