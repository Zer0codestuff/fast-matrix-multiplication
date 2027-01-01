import ConicMomentResponse
import Mathlib.Tactic.LinearCombination

/-! The rank-five short Hankel kernel has the two long shifts of
one pencil. A single surviving restriction gives a scalar grouped
response, including the possible exceptional node. This lemma
only uses the first two native moments; no residue argument needed. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators Polynomial
open Matrix Polynomial M3Atoms
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem affine_vector_at_two_zeros (u v:Fin 2→F) (t s:F) (hts:t≠s)
    (ht:u+t • v=0) (hs:u+s • v=0) :u=0∧v=0 := by
  have hv:v=0:=by
    funext j
    have e:=congrFun ht j
    have f:=congrFun hs j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e f ⊢
    exact (mul_eq_zero.mp (show (t-s)*v j=0 from by linear_combination e-f)).resolve_left (sub_ne_zero.mpr hts)
  exact ⟨by simpa [hv] using ht,hv⟩

theorem scalar_restriction_exception_unique (u v:Fin 2→F)
    (h:u≠0∨v≠0) (t:I→F) (ht:Function.Injective t):
    ∀ i j,u+t i • v=0→u+t j • v=0→i=j := by
  intro i j hi hj
  by_contra hn
  have hh:=affine_vector_at_two_zeros u v (t i) (t j) (fun he=>hn (ht he)) hi hj
  exact h.elim (fun h=>h hh.1) (fun h=>h hh.2)

theorem grouped_scalar_restriction (t:I→F) (ht:Function.Injective t)
    (B:I→Matrix (Fin 2) (Fin 3) F) (u v:Fin 3→F)
    (F0 F1:Fin 2→F) (hF:F0≠0∨F1≠0) (x:I→F)
    (hm0:∑ i,B i=0) (hm1:∑ i,t i • B i=0)
    (hRel:∀ i,x i • (F0+t i • F1)=0)
    (hEval:∀i,(B i).mulVec (u+t i • v)=x i • F1):
    ∀i,x i=0 := by
  by_cases hF1:F1=0
  · intro i
    have hh:=hRel i
    rw [hF1,smul_zero,add_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_right (hF.resolve_right (fun h=>h hF1))
  · have hs:∑i,x i • F1=0:=by
      simp_rw [←hEval,Matrix.mulVec_add,Matrix.mulVec_smul]
      rw [Finset.sum_add_distrib,←Matrix.sum_mulVec]
      have he:(∑i,t i • ((B i).mulVec v))=(∑i,t i • B i).mulVec v:=by
        rw [Matrix.sum_mulVec];simp_rw [Matrix.smul_mulVec]
      rw [he,hm0,hm1,Matrix.zero_mulVec,Matrix.zero_mulVec,add_zero]
    intro i
    by_contra hi
    have he:= (smul_eq_zero.mp (hRel i)).resolve_left hi
    have hj:∀ j,j≠i→x j=0:=by
      intro j hji
      by_contra hj0
      exact hji (scalar_restriction_exception_unique F0 F1 hF t ht j i
        ((smul_eq_zero.mp (hRel j)).resolve_left hj0) he)
    rw [Finset.sum_eq_single i (fun j _ hji=>by simp [hj j hji]) (by simp)] at hs
    exact hF1 ((smul_eq_zero.mp hs).resolve_left hi)

/-- The two complement columns have degree at most two and the
first column degree at most one. State the common numerator identity
on all three columns uniformly, with a zero leading first column. -/
theorem scalar_response_numerator (t:I→F)
    (B:I→Matrix (Fin 2) (Fin 3) F)
    (E:Fin 3→Matrix (Fin 3) (Fin 3) F) (x:I→F) (P:Matrix (Fin 2) (Fin 3) F)
    (hm:∀ r k,∀ l:Nat,l<2→∑ i,B i r k*(t i)^l=0)
    (hEval:∀ i,B i*(∑j:Fin 3,(t i)^j.val • E j)=x i • P):
    let R:Matrix (Fin 2) (Fin 3) F[X]:=fun p q=>momentNumerator t (fun i=>B i p q) 0
    let Z:Matrix (Fin 3) (Fin 3) F[X]:=fun p q=>∑j:Fin 3,X^j.val*C (E j p q)
    R*Z=(momentNumerator t x 0) • P.map C := by
  intro R Z
  apply Matrix.ext
  intro p q
  let w:Fin 3→I→F:=fun j i=>(B i*E j) p q
  have hw (j:Fin 3) (l:Nat) (hl:l<j.val):∑i,w j i*(t i)^l=0:=by
    have hl':l<2:=by omega
    change (∑i,(B i*E j) p q*(t i)^l)=0
    simp only [Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    calc
      _ = E j k q*(∑i,B i p k*(t i)^l):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _=0:=by rw [hm p k l hl',mul_zero]
  have he:∀ j:Fin 3,∑k:Fin 3,R p k*C (E j k q)=momentNumerator t (w j) 0:=by
    intro j
    dsimp [R,w]
    unfold momentNumerator
    simp only [pow_zero,mul_one,map_sum,Matrix.mul_apply,map_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro k hk
    ring
  calc
    (R*Z) p q = ∑j:Fin 3,X^j.val*momentNumerator t (w j) 0:=by
      change (∑k:Fin 3,R p k*(∑j:Fin 3,X^j.val*C (E j k q)))=_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [←he,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = momentNumerator t (fun i=>∑j:Fin 3,w j i*(t i)^j.val) 0:=conic_moment_numerator_identity t w hw
    _ = ((momentNumerator t x 0) • P.map C) p q:=by
      have hh:∀i,∑j:Fin 3,w j i*(t i)^j.val=x i*P p q:=by
        intro i
        have e:=congrFun (congrFun (hEval i) p) q
        simpa [Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,w,mul_comm] using e
      simp only [hh,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
      unfold momentNumerator
      simp only [pow_zero,mul_one,map_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem affine_response_numerator (t:I→F)
    (B:I→Matrix (Fin 2) (Fin 3) F)
    (E:Fin 3→Matrix (Fin 3) (Fin 3) F) (x:I→F) (P Q:Matrix (Fin 2) (Fin 3) F)
    (hx:∑ i,x i=0)
    (hm:∀ r k,∀ l:Nat,l<2→∑ i,B i r k*(t i)^l=0)
    (hEval:∀ i,B i*(∑j:Fin 3,(t i)^j.val • E j)=x i • (P+t i • Q)):
    let R:Matrix (Fin 2) (Fin 3) F[X]:=fun p q=>momentNumerator t (fun i=>B i p q) 0
    let Z:Matrix (Fin 3) (Fin 3) F[X]:=fun p q=>∑j:Fin 3,X^j.val*C (E j p q)
    R*Z=(momentNumerator t x 0) • (P.map (Polynomial.C:F→+*F[X])+(Polynomial.X:F[X]) • Q.map (Polynomial.C:F→+*F[X])) := by
  intro R Z
  apply Matrix.ext
  intro p q
  let w:Fin 3→I→F:=fun j i=>(B i*E j) p q
  have hw (j:Fin 3) (l:Nat) (hl:l<j.val):∑i,w j i*(t i)^l=0:=by
    have hl':l<2:=by omega
    change (∑i,(B i*E j) p q*(t i)^l)=0
    simp only [Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    calc
      _ = E j k q*(∑i,B i p k*(t i)^l):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _=0:=by rw [hm p k l hl',mul_zero]
  have he:∀ j:Fin 3,∑k:Fin 3,R p k*C (E j k q)=momentNumerator t (w j) 0:=by
    intro j
    dsimp [R,w]
    unfold momentNumerator
    simp only [pow_zero,mul_one,map_sum,Matrix.mul_apply,map_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro k hk
    ring
  calc
    (R*Z) p q = ∑j:Fin 3,X^j.val*momentNumerator t (w j) 0:=by
      change (∑k:Fin 3,R p k*(∑j:Fin 3,X^j.val*C (E j k q)))=_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [←he,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = momentNumerator t (fun i=>∑j:Fin 3,w j i*(t i)^j.val) 0:=conic_moment_numerator_identity t w hw
    _ = ((momentNumerator t x 0) • (P.map (Polynomial.C:F→+*F[X])+(Polynomial.X:F[X]) • Q.map (Polynomial.C:F→+*F[X]))) p q:=by
      have hh:∀i,∑j:Fin 3,w j i*(t i)^j.val=x i*P p q+(x i*t i)*Q p q:=by
        intro i
        have e:=congrFun (congrFun (hEval i) p) q
        simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul] at e
        change ∑j:Fin 3,(B i*E j) p q*(t i)^j.val=_
        calc
          _=∑j:Fin 3,(t i)^j.val*(B i*E j) p q:=by
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _=_:=by rw [e];ring
      simp_rw [hh]
      rw [momentNumerator_two_linear t x (fun i=>x i*t i) (P p q) (Q p q)]
      have hShift:momentNumerator t (fun i=>x i*t i) 0=X*momentNumerator t x 0:=by
        have he:=momentNumerator_shift t x 1 (by
          intro k hk
          have hk0:k=0:=by omega
          simpa [hk0] using hx)
        simpa [momentNumerator,pow_one] using he
      rw [hShift]
      simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.map_apply,smul_eq_mul]
      ring

set_option pp.fullNames true
#print axioms affine_vector_at_two_zeros
#print axioms scalar_restriction_exception_unique
#print axioms grouped_scalar_restriction
#print axioms scalar_response_numerator
#print axioms affine_response_numerator
end M3Integration
