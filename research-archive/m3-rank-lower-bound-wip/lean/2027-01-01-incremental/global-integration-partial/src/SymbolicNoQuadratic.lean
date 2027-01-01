import SymbolicNativeTape
import DenseNormalizedSource
import TangentWeightedDyads

/-! No nonzero quadratic vanishes on the rational symbolic
evaluated U bank. The proof clears a hypothetical rational
coefficient vector and specializes on a dense common source,
using the actual canonical no-conic premise there. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms M3NoConic MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def quadraticEvalPoly (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i:I) (j:Fin 6) :
    MvPolynomial (Fin 3) K :=
  physicalMaskPolynomial T i (quadPair j).1*physicalMaskPolynomial T i (quadPair j).2

theorem quadraticEvalPoly_eval
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (i:I) (j:Fin 6) :
    eval eta (quadraticEvalPoly T i j)=quadEvalWord T eta j i := by
  rw [quadraticEvalPoly,map_mul,physicalMaskPolynomial_eval,physicalMaskPolynomial_eval,quadEvalWord_formula]

theorem quadraticEvalPoly_symbolic
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i:I) (j:Fin 6) :
    algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (quadraticEvalPoly T i j)=
      quadEvalWord (symbolicTape T) (symbolicSource K) j i := by
  rw [quadraticEvalPoly,map_mul,physicalMaskPolynomial_symbolic,physicalMaskPolynomial_symbolic,
    physicalMaskPolynomial_eval,physicalMaskPolynomial_eval,quadEvalWord_formula]

theorem symbolic_no_quadric
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) :
    ∀ c:Fin 6→SourceField K,(∀ i,quad c (((symbolicTape T).U i).mulVec (symbolicSource K))=0)→c=0 := by
  intro c hc
  by_contra hn
  let R:=MvPolynomial (Fin 3) K
  let F:=SourceField K
  obtain ⟨d,q,hd,hq⟩:=clear_fraction_family (R:=R) (F:=F) c
  have hdF:algebraMap R F d≠0:=fun he=>hd (IsFractionRing.injective R F (by simpa using he))
  obtain ⟨j,hj⟩:∃ j:Fin 6,c j≠0:=by by_contra! h;exact hn (funext h)
  have hqj:q j≠0:=fun hz=>mul_ne_zero hdF hj (by rw [←hq,hz,map_zero])
  have hpoly(i:I):∑ k:Fin 6,q k*quadraticEvalPoly T i k=0 := by
    apply IsFractionRing.injective R F
    simp only [map_sum,map_mul,map_zero,hq,quadraticEvalPoly_symbolic]
    have hh:=hc i
    rw [quad_eval_word_sum] at hh
    rw [←mul_zero (algebraMap R F d),←hh,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [←mul_assoc]
    exact congrArg (fun z:F=>algebraMap R F d*c k*z) (quadraticEvalPoly_symbolic T i k)
  obtain ⟨eta,hη,c0,u0,hc0,⟨src⟩⟩:=normalized_source_polynomially_dense hm hi hAtoms (q j) hqj
  let coeff:Fin 6→K:=fun k=>eval eta (q k)
  have hquad(i:I):quad coeff (((T.rescaleU c0).U i).mulVec eta)=0 := by
    have hh:=congrArg (eval eta) (hpoly i)
    simp only [map_sum,map_mul,map_zero,quadraticEvalPoly_eval] at hh
    have he:quad coeff ((T.U i).mulVec eta)=0:=by
      rw [quad_eval_word_sum]
      exact hh
    change quad coeff (((c0 i)⁻¹ • T.U i).mulVec eta)=0
    rw [Matrix.smul_mulVec,quad_smul,he,mul_zero]
  have hzero:=src.hNoQuad coeff hquad
  exact hη (congrFun hzero j)

set_option pp.fullNames true
#print axioms quadraticEvalPoly_eval
#print axioms quadraticEvalPoly_symbolic
#print axioms symbolic_no_quadric
end M3Integration
