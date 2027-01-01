import HinvParamCurve
import HinvBinaryDegreeRigidity

/-! Polynomial coordinates of the sextic normal parameterization.
These are literal homogeneous polynomials; no additional geometric
regularity theorem or rational inverse choice is used. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped BigOperators Matrix
variable {F:Type*} [Field F]

def veronesePolynomial (n:Nat) (j:Fin (n+1)):MvPolynomial (Fin 2) F :=
  X 0^(n-j.val)*X 1^j.val

theorem veronesePolynomial_homogeneous (n:Nat) (j:Fin (n+1)):
    (veronesePolynomial (F:=F) n j).IsHomogeneous n := by
  unfold veronesePolynomial
  have ha:((X 0:MvPolynomial (Fin 2) F)^(n-j.val)).IsHomogeneous (n-j.val):=by
    simpa using (isHomogeneous_X F (0:Fin 2)).pow (n-j.val)
  have hb:((X 1:MvPolynomial (Fin 2) F)^j.val).IsHomogeneous j.val:=by
    simpa using (isHomogeneous_X F (1:Fin 2)).pow j.val
  have hh:=ha.mul hb
  rwa [show n-j.val+j.val=n by omega] at hh

theorem veronesePolynomial_eval (x:Fin 2→F) (n:Nat) (j:Fin (n+1)):
    eval x (veronesePolynomial n j)=veroneseHom (x 0) (x 1) n j := by
  simp [veronesePolynomial,veroneseHom,map_mul,map_pow]

def polynomialLinearImage {J L:Type*} [Fintype J]
    (T:(J→F)→ₗ[F](L→F)) (p:J→MvPolynomial (Fin 2) F) (i:L) :
    MvPolynomial (Fin 2) F :=
  ∑ j:J,C (T (Pi.single j 1) i)*p j

theorem polynomialLinearImage_homogeneous {J L:Type*} [Fintype J]
    (T:(J→F)→ₗ[F](L→F)) (p:J→MvPolynomial (Fin 2) F) (d:Nat)
    (hp:∀j,(p j).IsHomogeneous d) (i:L):
    (polynomialLinearImage T p i).IsHomogeneous d := by
  change polynomialLinearImage T p i∈homogeneousSubmodule (Fin 2) F d
  unfold polynomialLinearImage
  exact Submodule.sum_mem _ (fun j _=>(hp j).C_mul _)

theorem polynomialLinearImage_eval {J L:Type*} [Fintype J]
    (T:(J→F)→ₗ[F](L→F)) (p:J→MvPolynomial (Fin 2) F) (x:Fin 2→F) (i:L):
    eval x (polynomialLinearImage T p i)=T (fun j=>eval x (p j)) i := by
  have hsum:(∑j:J,(eval x (p j)) • Pi.single j (1:F))=(fun j=>eval x (p j)):=by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  conv_rhs=>rw [←hsum,map_sum]
  simp [polynomialLinearImage,map_sum,map_mul,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

def shortPolynomial (r:Fin 7→Fin 3→F) (h:Function.Bijective (movingHankel6 r).mulVecLin) (j:Fin 2×Fin 3) :
    MvPolynomial (Fin 2) F :=
  polynomialLinearImage (shortHankelEquiv r h).symm.toLinearMap (veronesePolynomial 5) j

def longPolynomial (r:Fin 7→Fin 3→F) (h:Function.Bijective (movingHankel6 r).mulVecLin) (j:Fin 3×Fin 3):
    MvPolynomial (Fin 2) F :=
  ![-X 1*shortPolynomial r h (0,j.2),
    X 0*shortPolynomial r h (0,j.2)-X 1*shortPolynomial r h (1,j.2),
    X 0*shortPolynomial r h (1,j.2)] j.1

theorem shortPolynomial_homogeneous (r:Fin 7→Fin 3→F) (h:Function.Bijective (movingHankel6 r).mulVecLin) (j:Fin 2×Fin 3):
    (shortPolynomial r h j).IsHomogeneous 5 :=
  polynomialLinearImage_homogeneous _ _ 5 (veronesePolynomial_homogeneous 5) j

theorem longPolynomial_homogeneous (r:Fin 7→Fin 3→F) (h:Function.Bijective (movingHankel6 r).mulVecLin) (j:Fin 3×Fin 3):
    (longPolynomial r h j).IsHomogeneous 6 := by
  rcases j with ⟨p,q⟩
  have hU:=shortPolynomial_homogeneous r h (0,q)
  have hV:=shortPolynomial_homogeneous r h (1,q)
  have hx0:=isHomogeneous_X F (0:Fin 2)
  have hx1:=isHomogeneous_X F (1:Fin 2)
  fin_cases p
  · exact hx1.neg.mul hU
  · exact (hx0.mul hU).sub (hx1.mul hV)
  · exact hx0.mul hV

theorem shortPolynomial_eval (r:Fin 7→Fin 3→F) (h:Function.Bijective (movingHankel6 r).mulVecLin)
    (x:Fin 2→F) (j:Fin 2×Fin 3):
    eval x (shortPolynomial r h j)=(shortHankelEquiv r h).symm (veroneseHom (x 0) (x 1) 5) j := by
  rw [shortPolynomial,polynomialLinearImage_eval]
  rw [show (fun k:Fin 6=>eval x (veronesePolynomial 5 k))=veroneseHom (x 0) (x 1) 5 from
    funext (veronesePolynomial_eval x 5)]
  rfl

theorem longPolynomial_eval (r:Fin 7→Fin 3→F) (h:Function.Bijective (movingHankel6 r).mulVecLin)
    (x:Fin 2→F) (j:Fin 3×Fin 3):
    eval x (longPolynomial r h j)=longNormalParam r h (x 0) (x 1) j := by
  rcases j with ⟨p,q⟩
  let z:=(shortHankelEquiv r h).symm (veroneseHom (x 0) (x 1) 5)
  have hc:=homogeneousRootFactor_cells (x 0) (x 1) z q
  fin_cases p
  · change eval x (-X 1*shortPolynomial r h (0,q))=homogeneousRootFactor (x 0) (x 1) z (0,q)
    rw [hc.1]
    simp [map_mul,map_neg,shortPolynomial_eval,z]
  · change eval x (X 0*shortPolynomial r h (0,q)-X 1*shortPolynomial r h (1,q))=homogeneousRootFactor (x 0) (x 1) z (1,q)
    rw [hc.2.1]
    simp [map_mul,map_sub,shortPolynomial_eval,z]
  · change eval x (X 0*shortPolynomial r h (1,q))=homogeneousRootFactor (x 0) (x 1) z (2,q)
    rw [hc.2.2]
    simp [map_mul,shortPolynomial_eval,z]

theorem long_parameter_coordinate_curve (r:Fin 7→Fin 3→F)
    (h:Function.Bijective (movingHankel6 r).mulVecLin)
    (T:(Fin 3×Fin 3→F)→ₗ[F](Fin 4→F))
    (hT:∀ z,z∈(movingHankel5 r).mulVecLin.ker→z≠0→T z≠0):
    ∃ k:Fin 4→MvPolynomial (Fin 2) F,(∀i,(k i).IsHomogeneous 6)∧
      BinaryBasepointFree k∧∀ x:Fin 2→F,∀i,
        eval x (k i)=T (longNormalParam r h (x 0) (x 1)) i := by
  let k:=polynomialLinearImage T (longPolynomial r h)
  have hHom(i:Fin 4):(k i).IsHomogeneous 6:=
    polynomialLinearImage_homogeneous T _ 6 (longPolynomial_homogeneous r h) i
  have hEval(x:Fin 2→F)(i:Fin 4):eval x (k i)=T (longNormalParam r h (x 0) (x 1)) i:=by
    rw [polynomialLinearImage_eval]
    rw [show (fun j:Fin 3×Fin 3=>eval x (longPolynomial r h j))=longNormalParam r h (x 0) (x 1) from
      funext (longPolynomial_eval r h x)]
  refine ⟨k,hHom,?_,hEval⟩
  intro x hx
  have hn:x 0≠0∨x 1≠0:=by
    by_contra hn
    push Not at hn
    apply hx
    funext i
    fin_cases i <;> simp [hn.1,hn.2]
  have hz:=longNormalParam_nonzero r h (x 0) (x 1) hn
  have hm:longNormalParam r h (x 0) (x 1)∈(movingHankel5 r).mulVecLin.ker:=
    (longNormalParam_mem r h (x 0) (x 1) hn).1
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord (hT _ hm hz)
  exact ⟨i,by rw [hEval];exact hi⟩

set_option pp.fullNames true
#print axioms veronesePolynomial_homogeneous
#print axioms polynomialLinearImage_homogeneous
#print axioms polynomialLinearImage_eval
#print axioms longPolynomial_homogeneous
#print axioms longPolynomial_eval
#print axioms long_parameter_coordinate_curve
end M3Integration
