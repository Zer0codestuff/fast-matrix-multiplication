import HinvWeightedHomogeneity
import HinvPrimitiveRankOne
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Primitive factorization of a homogeneous rank-one matrix has
uniform component weights. Apply independently to two weights for
the Segre chart, or to the (1,1,2) cone chart. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
variable {K X I J :Type*} [Field K] [Fintype I]

theorem weighted_rankOne_factor_uniform
    (w:X→Nat) (u:I→MvPolynomial X K) (v:J→MvPolynomial X K)
    (hu:u≠0) (hv:v≠0) (h:Nat)
    (hp:∀i j,(u i*v j).IsWeightedHomogeneous w h) :
    ∃ a b:Nat,a+b=h∧(∀i,(u i).IsWeightedHomogeneous w a)∧
      (∀j,(v j).IsWeightedHomogeneous w b) := by
  obtain ⟨i0,hi0⟩:∃i,u i≠0:=by
    by_contra hn
    push Not at hn
    exact hu (funext hn)
  obtain ⟨j0,hj0⟩:∃j,v j≠0:=by
    by_contra hn
    push Not at hn
    exact hv (funext hn)
  obtain ⟨a,b,hab,ha,hb⟩:=weighted_homogeneous_factors w hi0 hj0 (hp i0 j0)
  refine ⟨a,b,hab,?_,?_⟩
  · intro i
    by_cases hz:u i=0
    · rw [hz];exact isWeightedHomogeneous_zero _ _ _
    · obtain ⟨a',b',hab',ha',hb'⟩:=weighted_homogeneous_factors w hz hj0 (hp i j0)
      have hbb':b=b':=weighted_homogeneous_degree_unique w hj0 hb hb'
      have haa':a=a':=by omega
      rwa [haa']
  · intro j
    by_cases hz:v j=0
    · rw [hz];exact isWeightedHomogeneous_zero _ _ _
    · obtain ⟨a',b',hab',ha',hb'⟩:=weighted_homogeneous_factors w hi0 hz (hp i0 j)
      have haa':a=a':=weighted_homogeneous_degree_unique w hi0 ha ha'
      have hbb':b=b':=by omega
      rwa [hbb']

theorem weighted_primitive_rankOne_columns
    (w:X→Nat) (A:Matrix I J (MvPolynomial X K)) (hA:A≠0) (h:Nat)
    (hminor:∀i i' j j',A i j*A i' j'=A i' j*A i j')
    (hHom:∀i j,(A i j).IsWeightedHomogeneous w h) :
    ∃ (u:I→MvPolynomial X K)(v:J→MvPolynomial X K)(a b:Nat),
      u≠0∧v≠0∧PrimitiveVector u∧a+b=h∧
      (∀i,(u i).IsWeightedHomogeneous w a)∧
      (∀j,(v j).IsWeightedHomogeneous w b)∧∀i j,A i j=u i*v j := by
  obtain ⟨u,v,hu,hprim,he⟩:=primitive_rankOne_columns A hA hminor
  have hv:v≠0:=by
    intro hz
    apply hA
    ext i j
    simp [he,hz]
  obtain ⟨a,b,hab,ha,hb⟩:=weighted_rankOne_factor_uniform w u v hu hv h (fun i j=>by rw [←he];exact hHom i j)
  exact ⟨u,v,a,b,hu,hv,hprim,hab,ha,hb,he⟩

set_option pp.fullNames true
#print axioms weighted_rankOne_factor_uniform
#print axioms weighted_primitive_rankOne_columns
end M3Integration
