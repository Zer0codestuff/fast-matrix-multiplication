import HinvHomogeneousMultiplicity
import HinvPolynomialParameter
import HinvHomogeneousCurveSubstitution

/-! Transport the affine distinct-node count to the homogeneous
normal parametrization (s,t) with affine chart s=1. Linear and
determinant response relations retain the infinity point. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {F J:Type*} [Field F] [IsAlgClosed F] [Fintype J] [DecidableEq J]

def binarySwap (p:MvPolynomial (Fin 2) F):MvPolynomial (Fin 2) F:=
  rename (Equiv.swap (0:Fin 2) 1) p

theorem binarySwap_eval (p:MvPolynomial (Fin 2) F) (s t:F):
    eval ![s,t] (binarySwap p)=eval ![t,s] p := by
  rw [binarySwap,eval_rename]
  rw [show (![s,t]:Fin 2→F) ∘ ⇑(Equiv.swap (0:Fin 2) 1)=![t,s] from by
    funext i;fin_cases i <;> simp [Equiv.swap_apply_def,Function.comp_apply]]

theorem binarySwap_homogeneous (p:MvPolynomial (Fin 2) F) {d:Nat}
    (hp:p.IsHomogeneous d):(binarySwap p).IsHomogeneous d:=hp.rename_isHomogeneous

theorem binarySwap_zero (p:MvPolynomial (Fin 2) F) (hp:binarySwap p=0):p=0 := by
  apply MvPolynomial.funext
  intro x
  have hh:=congrArg (eval (![x 1,x 0]:Fin 2→F)) hp
  rw [binarySwap_eval,map_zero] at hh
  have he:(![x 0,x 1]:Fin 2→F)=x:=by funext i;fin_cases i <;>rfl
  rw [he] at hh
  simpa using hh

theorem sextic_linear_pullback_zero (p:MvPolynomial (Fin 2) F) (h:p.IsHomogeneous 6)
    (t:J→F) (ht:Function.Injective t) (hn:7≤Fintype.card J)
    (hroot:∀j,eval ![1,t j] p=0):p=0 := by
  apply binarySwap_zero
  apply binaryAffine_homogeneous_zero _ 6 (binarySwap_homogeneous p h)
  let q:=binaryAffine (binarySwap p)
  by_contra hq
  have hdiv(j:J):(Polynomial.X-Polynomial.C (t j))^(1:Nat)∣q:=by
    rw [pow_one]
    apply Polynomial.dvd_iff_isRoot.mpr
    change q.eval (t j)=0
    rw [binaryAffine_eval,binarySwap_eval]
    exact hroot j
  have hh:=weighted_root_count q hq t ht (fun _=>1) (fun _=>by decide) hdiv
  have hd:=binaryAffine_degree_le (binarySwap p) 6 (binarySwap_homogeneous p h)
  change q.natDegree≤6 at hd
  simp at hh
  omega

theorem sextic_response_det_pullback_zero
    (a b c d:MvPolynomial (Fin 2) F)
    (ha:a.IsHomogeneous 6) (hb:b.IsHomogeneous 6)
    (hc:c.IsHomogeneous 6) (hd:d.IsHomogeneous 6)
    (t:J→F) (ht:Function.Injective t) (m:J→Nat)
    (hm:∀j,m j=1∨m j=2) (hcount:13≤∑j,m j)
    (hroot:∀j,eval ![1,t j] (a*d-b*c)=0)
    (hdouble:∀j,m j=2→eval ![1,t j] a=0∧eval ![1,t j] b=0∧
      eval ![1,t j] c=0∧eval ![1,t j] d=0):
    a*d-b*c=0 := by
  apply binarySwap_zero
  have hh:=homogeneous_response_det_zero (binarySwap a) (binarySwap b)
    (binarySwap c) (binarySwap d) (binarySwap_homogeneous a ha) (binarySwap_homogeneous b hb)
    (binarySwap_homogeneous c hc) (binarySwap_homogeneous d hd)
    t ht m hm hcount
    (fun j=>by
      change eval ![t j,1] (binarySwap a*binarySwap d-binarySwap b*binarySwap c)=0
      have he:binarySwap (a*d-b*c)=binarySwap a*binarySwap d-binarySwap b*binarySwap c:=by simp [binarySwap]
      rw [←he,binarySwap_eval]
      exact hroot j)
    (fun j hj=>by simpa only [binarySwap_eval] using hdouble j hj)
  simpa only [binarySwap,map_sub,map_mul] using hh

set_option pp.fullNames true
#print axioms binarySwap_eval
#print axioms binarySwap_homogeneous
#print axioms sextic_linear_pullback_zero
#print axioms sextic_response_det_pullback_zero
end M3Integration
