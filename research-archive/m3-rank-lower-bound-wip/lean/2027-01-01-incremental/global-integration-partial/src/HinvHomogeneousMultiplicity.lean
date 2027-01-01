import HinvBinaryCoprime
import PolynomialResponseMultiplicity
import Mathlib.Algebra.MvPolynomial.Funext

/-! The affine determinant multiplicity argument extends to the
entire homogeneous binary curve, including infinity. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {F J:Type*} [Field F] [IsAlgClosed F] [Fintype J] [DecidableEq J]

theorem binaryAffine_homogeneous_zero
    (p:MvPolynomial (Fin 2) F) (d:Nat) (hp:p.IsHomogeneous d)
    (hz:binaryAffine p=0):p=0 := by
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_cases hx:x 1=0
  · have he:x=x 0 • ![(1:F),0]:=by
      funext i
      fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul,hx]
    have htop:=binaryAffine_leading_coeff p d hp
    rw [hz,Polynomial.coeff_zero] at htop
    rw [he,hp.eval_smul,←htop,mul_zero]
  · have he:x=x 1 • ![x 0/x 1,1]:=by
      funext i
      fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul,hx,div_eq_mul_inv,mul_assoc,mul_left_comm]
    have hval:=binaryAffine_eval p (x 0/x 1)
    rw [hz,Polynomial.eval_zero] at hval
    rw [he,hp.eval_smul,←hval,mul_zero]

theorem homogeneous_response_det_zero
    (a b c d:MvPolynomial (Fin 2) F)
    (ha:a.IsHomogeneous 6) (hb:b.IsHomogeneous 6)
    (hc:c.IsHomogeneous 6) (hd:d.IsHomogeneous 6)
    (t:J→F) (ht:Function.Injective t) (m:J→Nat)
    (hm:∀j,m j=1∨m j=2) (hcount:13≤∑j,m j)
    (hroot:∀j,eval ![t j,1] (a*d-b*c)=0)
    (hdouble:∀j,m j=2→eval ![t j,1] a=0∧eval ![t j,1] b=0∧
      eval ![t j,1] c=0∧eval ![t j,1] d=0):
    a*d-b*c=0 := by
  have hh:(a*d-b*c).IsHomogeneous 12:=(ha.mul hd).sub (hb.mul hc)
  apply binaryAffine_homogeneous_zero _ 12 hh
  have hz:=sextic_response_det_zero (binaryAffine a) (binaryAffine b) (binaryAffine c) (binaryAffine d)
    (binaryAffine_degree_le a 6 ha) (binaryAffine_degree_le b 6 hb)
    (binaryAffine_degree_le c 6 hc) (binaryAffine_degree_le d 6 hd)
    t ht m hm hcount (fun j=>by
      rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,binaryAffine_eval,binaryAffine_eval,binaryAffine_eval,binaryAffine_eval]
      simpa only [map_sub,map_mul] using hroot j)
    (fun j hj=>by
      obtain ⟨h0,h1,h2,h3⟩:=hdouble j hj
      simpa only [binaryAffine_eval] using And.intro h0 (And.intro h1 (And.intro h2 h3)))
  simpa only [binaryAffine,map_mul,map_sub] using hz

set_option pp.fullNames true
#print axioms binaryAffine_homogeneous_zero
#print axioms homogeneous_response_det_zero
end M3Integration
