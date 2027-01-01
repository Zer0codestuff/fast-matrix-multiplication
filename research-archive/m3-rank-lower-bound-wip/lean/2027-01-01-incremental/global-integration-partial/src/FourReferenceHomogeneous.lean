import FourReferenceScalar
import FourReferenceHomogeneousDiagonal
noncomputable section
open scoped Matrix BigOperators
namespace M3Atoms
open Matrix
variable {K : Type*} [Field K]

/-- Every input entry homogeneous of degree one gives a homogeneous
degree-four polynomial gauge, with the fixed inverse reference
matrix contributing no degree. -/
theorem frameGauge_homogeneous
    {X : Type*} [Fintype X]
    (F : Matrix (Fin 3) (Fin 3) (MvPolynomial X K))
    (f : Fin 3→MvPolynomial X K) (bInv : Fin 3→K)
    (Vinv : Matrix (Fin 3) (Fin 3) K)
    (hF : ∀ i j,(F i j).IsHomogeneous 1)
    (hf : ∀ i,(f i).IsHomogeneous 1) :
    ∀ i j,((frameGauge F f (fun i=>MvPolynomial.C (bInv i)) (Vinv.map MvPolynomial.C)) i j).IsHomogeneous 4 := by
  let v:=F.adjugate.mulVec f
  let D:=Matrix.diagonal (fun i=>v i*MvPolynomial.C (bInv i))
  let V:Matrix (Fin 3) (Fin 3) (MvPolynomial X K):=Vinv.map MvPolynomial.C
  have ha:∀i j,(F.adjugate i j).IsHomogeneous 2:=
    M3Integration.matrixPolynomial_adjugate_homogeneous F hF
  have hv:∀i,(v i).IsHomogeneous 3:=reference_homogeneous_mulVec F.adjugate f 2 1 ha hf
  have hD:∀i j,(D i j).IsHomogeneous 3:=reference_homogeneous_diag_const v bInv 3 hv
  have hFD:∀i j,((F*D) i j).IsHomogeneous 4:=reference_homogeneous_mul F D 1 3 hF hD
  have hV:∀i j,(V i j).IsHomogeneous 0:=fun i j=>MvPolynomial.isHomogeneous_C _ _
  exact reference_homogeneous_mul (F*D) V 4 0 hFD hV

set_option pp.fullNames true
#print axioms frameGauge_homogeneous
end M3Atoms
