import HinvAdjugateBinaryFactor
import HinvBinaryCoprime
import HinvRestrictionImage

/-! The adjugate factor of degree ten supplies all degree-ten
polynomial multiples of the two coprime combinations; the
degree-ten ambient restriction image has dimension at least 61. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped BigOperators Matrix
variable {F:Type*} [Field F] [IsAlgClosed F]

def affineCurve {n:Nat} (k:Fin n→MvPolynomial (Fin 2) F):Fin n→Polynomial F:=
  fun i=>binaryAffine (k i)

theorem affineCurve_substitution {n:Nat} (k:Fin n→MvPolynomial (Fin 2) F)
    (p:MvPolynomial (Fin n) F):
    aeval (affineCurve k) p=binaryAffine (aeval k p) := by
  change _=(aeval (![Polynomial.X,1]:Fin 2→Polynomial F)) (aeval k p)
  rw [MvPolynomial.comp_aeval_apply]
  rfl

theorem binaryAffine_veronese (i:Fin 3):
    binaryAffine (binaryVeronese (K:=F) i)=Polynomial.X^(2-i.val) := by
  fin_cases i <;> simp [binaryAffine,binaryVeronese,map_mul,map_pow]

open Polynomial in
theorem adjugate_image_monomial {n:Nat} (k:Fin n→MvPolynomial (Fin 2) F)
    (P:Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) F))
    (hP:∀i j,(P i j).IsHomogeneous 2)
    (ell:Fin 3→MvPolynomial (Fin 2) F)
    (he:∀i j,aeval k (P i j)=binaryVeronese i*ell j)
    (j:Fin 3) (r:Nat) (hr:r≤2):
    binaryAffine (ell j)*Polynomial.X^r∈homogeneousImage (affineCurve k) 2 := by
  let i:Fin 3:=⟨2-r,by omega⟩
  refine ⟨P i j,hP i j,?_⟩
  change MvPolynomial.aeval (affineCurve k) (P i j)=_
  rw [affineCurve_substitution,he]
  change (MvPolynomial.aeval (![Polynomial.X,1]:Fin 2→F[X])) (_*_)=_
  rw [map_mul]
  change binaryAffine (binaryVeronese i)*binaryAffine (ell j)=_
  rw [binaryAffine_veronese,show 2-i.val=r by dsimp [i];omega,mul_comm]

open Polynomial in
theorem adjugate_image_linearCombination {n:Nat} (k:Fin n→MvPolynomial (Fin 2) F)
    (P:Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) F))
    (hP:∀i j,(P i j).IsHomogeneous 2)
    (ell:Fin 3→MvPolynomial (Fin 2) F)
    (he:∀i j,aeval k (P i j)=binaryVeronese i*ell j)
    (c:Fin 3→F) (r:Nat) (hr:r≤2):
    binaryAffine (binaryLinearCombination ell c)*Polynomial.X^r∈homogeneousImage (affineCurve k) 2 := by
  rw [binaryLinearCombination_affine,Finset.sum_mul]
  apply Submodule.sum_mem
  intro j hj
  rw [mul_assoc]
  rw [←Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (adjugate_image_monomial k P hP ell he j r hr)

theorem adjugate_image_dim_at_least61 {n:Nat} (k:Fin n→MvPolynomial (Fin 2) F)
    (P:Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) F))
    (hP:∀i j,(P i j).IsHomogeneous 2)
    (hAT:∀i j,(aeval k (P i j)).IsHomogeneous 12)
    (hbase:∀x:Fin 2→F,x≠0→∃i j,eval x (aeval k (P i j))≠0)
    (hcross:∀x:Fin 2→F,x≠0→∀i i' j,
      eval x (binaryVeronese i)*eval x (aeval k (P i' j))=
        eval x (binaryVeronese i')*eval x (aeval k (P i j))) :
    61≤Module.finrank F (homogeneousImage (affineCurve k) 10) := by
  let A:=P.map (aeval k)
  obtain ⟨ell,hEll,hHom,he⟩:=adjugate_binary_factor A hAT hbase hcross
  obtain ⟨i,c,hL,hM,hcop⟩:=binary_basepointfree_coprime_affine ell 10 (by decide) hHom hEll
  exact homogeneousImage_adjugate_lower (affineCurve k) (binaryAffine (ell i))
    (binaryAffine (binaryLinearCombination ell c)) hL hM hcop
    (adjugate_image_monomial k P hP ell he i) (adjugate_image_linearCombination k P hP ell he c)

set_option pp.fullNames true
#print axioms affineCurve_substitution
#print axioms binaryAffine_veronese
#print axioms adjugate_image_monomial
#print axioms adjugate_image_linearCombination
#print axioms adjugate_image_dim_at_least61
end M3Integration
