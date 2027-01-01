import BZeroAffineBasePack


/- SOURCE R09LinearWitness.lean -/
namespace M3R09Linear
open M3Laurent
variable {K:Type*} [Field K]
/-- The exact finite certificate obligation, made explicit to separate
generic algebra verification from the bounded kernel reductions.
No instance is declared here. The final physical theorem constructs it
from the actual checked source, trace and basis tables. -/
class LinearCertificate : Prop where
  stored:∀j<231,storedCheck j=true
  trace:∀j<234,certCheck j=true
  basis:∀s<39,∀j<9,basisCheck s j=true

variable [LinearCertificate]
theorem exact_affine_family (x:Fin 3→K) (z:Nat→K)
    (hx:∀i,x i≠0) (hz:z 234=1)
    (hsource:∀i<729,rowEval x z (sourceRow i)=0) {j:Nat} (hj:j<234):
    z j=eval x (affineAt j).c + eval x (affineAt j).u*z 47 +
      eval x (affineAt j).v*z 192 + eval x (affineAt j).w*z 202:=
  affine_from_checks x z hx hz LinearCertificate.stored LinearCertificate.trace hsource hj

theorem exact_space_coordinates (x:Fin 3→K) (z:Nat→K)
    (hx:∀i,x i≠0) {s j:Nat} (hs:s<39) (hj:j<9)
    (hC:∀k,rowEval x z (constraintAt s k)=0):
    rowEval x z (basisTarget s j)=0:=
  basis_from_check x z hx s j hC (LinearCertificate.basis s hs j hj)
end M3R09Linear
#print axioms M3R09Linear.exact_affine_family
#print axioms M3R09Linear.exact_space_coordinates
