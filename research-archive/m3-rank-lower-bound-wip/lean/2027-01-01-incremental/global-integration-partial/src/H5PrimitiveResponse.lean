import HinvPrimitiveRankOne
import H5ScalarRestriction
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Primitive scalar-response numerator. Instead of counting the
multiples of two coprime binary forms, extract a primitive vector.
The moment numerator is divisible by this entire primitive vector;
its degree drop therefore bounds the number of nonzero groups. -/
noncomputable section
namespace M3Integration
open Classical Polynomial
open scoped Matrix BigOperators
open M3Atoms
variable {F I J:Type*} [Field F] [Fintype I] [DecidableEq I] [Fintype J]

def bankNumerator (t:I→F) (W:I→J→F):J→F[X]:=fun j=>momentNumerator t (fun i=>W i j) 0

theorem bankNumerator_eval_node (t:I→F) (W:I→J→F) (i:I) (j:J):
    (bankNumerator t W j).eval (t i)=W i j*(∏ k∈Finset.univ.erase i,(t i-t k)) := by
  simpa [bankNumerator] using momentNumerator_eval_node t (fun i=>W i j) 0 i

theorem bankNumerator_nonzero (t:I→F) (W:I→J→F) (ht:Function.Injective t)
    (hW:∃i j,W i j≠0):bankNumerator t W≠0 := by
  obtain ⟨i,j,hij⟩:=hW
  intro hz
  exact momentNumerator_nonzero t (fun i=>W i j) ht i hij (congrFun hz j)

theorem scalar_numerator_primitive (R N:J→F[X]) (D S:F[X])
    (hD:D≠0) (hR:R≠0) (he:∀j,D*R j=S*N j):
    ∃ (g c:F[X])(P:J→F[X]),g≠0∧c≠0∧P≠0∧PrimitiveVector P∧
      (∀j,N j=g*P j)∧(∀j,R j=c*P j) := by
  have hN:N≠0:=by
    intro hz
    apply hR
    funext j
    have hh:=he j
    rw [hz,Pi.zero_apply,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hD
  obtain ⟨g,P,hg,hP,hprim,hNP⟩:=primitiveVector_extract N hN
  have hcross:∀i j,P i*R j=P j*R i:=by
    intro i j
    apply mul_left_cancel₀ hD
    calc
      D*(P i*R j)=P i*(D*R j):=by ring
      _=P j*(D*R i):=by rw [he,he,hNP,hNP];ring
      _=D*(P j*R i):=by ring
  obtain ⟨c,hc⟩:=primitiveVector_proportional P R hP hprim hcross
  have hc0:c≠0:=by intro hz;apply hR;funext j;simp [hc j,hz]
  exact ⟨g,c,P,hg,hc0,hP,hprim,hNP,hc⟩

theorem primitive_response_degree_budget (t:I→F) (W:I→J→F) (ht:Function.Injective t)
    (hW:∃i j,W i j≠0)
    (m:Nat) (hm:∀ j,∀k<m,∑i,W i j*(t i)^k=0)
    (N:J→F[X]) (D S:F[X]) (hD:D≠0) (he:∀j,D*bankNumerator t W j=S*N j):
    ∃(g c:F[X])(P:J→F[X]),g≠0∧c≠0∧P≠0∧PrimitiveVector P∧
      (∀j,N j=g*P j)∧(∀j,bankNumerator t W j=c*P j)∧
      (∀j,P j≠0→(P j).natDegree+m≤Fintype.card I-1)∧
      (∀i,∃a:F,∀j,W i j=a*(P j).eval (t i)) := by
  obtain ⟨g,c,P,hg,hc,hP,hprim,hNP,hRP⟩:=
    scalar_numerator_primitive (bankNumerator t W) N D S hD (bankNumerator_nonzero t W ht hW) he
  refine ⟨g,c,P,hg,hc,hP,hprim,hNP,hRP,?_,?_⟩
  · intro j hj
    have hRj:momentNumerator t (fun i=>W i j) 0≠0:=by
      change bankNumerator t W j≠0
      rw [hRP]
      exact mul_ne_zero hc hj
    have hh:=momentNumerator_degree_drop t (fun i=>W i j) m (hm j) hRj
    change (bankNumerator t W j).natDegree+m≤Fintype.card I-1 at hh
    rw [hRP,Polynomial.natDegree_mul hc hj] at hh
    omega
  · intro i
    let b:=∏k∈Finset.univ.erase i,(t i-t k)
    have hb:b≠0:=by
      dsimp [b]
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      exact sub_ne_zero.mpr (fun hh=>(Finset.mem_erase.mp hk).1 (ht hh).symm)
    refine ⟨c.eval (t i)/b,?_⟩
    intro j
    have hh:=bankNumerator_eval_node t W i j
    rw [hRP,Polynomial.eval_mul] at hh
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hb).mpr
    exact hh.symm

set_option pp.fullNames true
#print axioms bankNumerator_eval_node
#print axioms bankNumerator_nonzero
#print axioms scalar_numerator_primitive
#print axioms primitive_response_degree_budget
end M3Integration
