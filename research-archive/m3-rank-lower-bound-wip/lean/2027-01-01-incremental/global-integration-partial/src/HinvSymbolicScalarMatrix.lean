import SymbolicFixedLine
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A constant literal matrix preserving the single rational generic
line must be a scalar matrix. Exact polynomial identity extends the
generic property to all ground vectors. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def symbolicMatrixEvalPoly (A:MatThree K) (i:Fin 3):MvPolynomial (Fin 3) K :=
  ∑ j:Fin 3,MvPolynomial.C (A i j)*MvPolynomial.X j

theorem symbolicMatrixEvalPoly_symbolic (A:MatThree K) (i:Fin 3):
    algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (symbolicMatrixEvalPoly A i)=
      (A.map (sourceEmbedding K)).mulVec (symbolicSource K) i := by
  simp [symbolicMatrixEvalPoly,Matrix.mulVec,dotProduct,symbolicSource,sourceEmbedding,map_sum,map_mul]

theorem symbolicMatrixEvalPoly_ground (A:MatThree K) (i:Fin 3) (x:Fin 3→K):
    eval x (symbolicMatrixEvalPoly A i)=A.mulVec x i := by
  simp [symbolicMatrixEvalPoly,Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem pointwise_eigen_scalar (A:MatThree K)
    (h:∀x:Fin 3→K,∀p q:Fin 3,A.mulVec x p*x q=A.mulVec x q*x p) :
    ∃ c:K,A=c • (1:MatThree K) := by
  have hoff(i j:Fin 3)(hij:i≠j):A i j=0:=by
    have hh:=h (Pi.single j (1:K)) i j
    rw [Matrix.mulVec_single_one] at hh
    simpa [Pi.single_apply,hij,Ne.symm hij,Matrix.col] using hh
  have hdiag(i j:Fin 3):A i i=A j j:=by
    by_cases hij:i=j
    · simp [hij]
    · have hh:=h ((Pi.single i (1:K):Fin 3→K)+Pi.single j 1) i j
      rw [Matrix.mulVec_add,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hh
      simpa [Pi.add_apply,Pi.single_apply,hij,Ne.symm hij,Matrix.col,hoff i j hij,hoff j i (Ne.symm hij)] using hh
  refine ⟨A 0 0,?_⟩
  ext i j
  by_cases hij:i=j
  · subst j
    simpa [Matrix.smul_apply,Matrix.one_apply] using hdiag i 0
  · simp [hoff i j hij,Matrix.smul_apply,Matrix.one_apply,hij]

theorem symbolic_eigen_scalar (A:MatThree K) (s:SourceField K)
    (h:(A.map (sourceEmbedding K)).mulVec (symbolicSource K)=s • symbolicSource K) :
    ∃ c:K,A=c • (1:MatThree K) := by
  apply pointwise_eigen_scalar
  intro x p q
  let R:=MvPolynomial (Fin 3) K
  let F:=SourceField K
  have hp:symbolicMatrixEvalPoly A p*MvPolynomial.X q=
      symbolicMatrixEvalPoly A q*MvPolynomial.X p := by
    apply IsFractionRing.injective R F
    change algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (_*_)=_
    rw [map_mul,map_mul,symbolicMatrixEvalPoly_symbolic,symbolicMatrixEvalPoly_symbolic]
    change (A.map (sourceEmbedding K)).mulVec (symbolicSource K) p * symbolicSource K q =
      (A.map (sourceEmbedding K)).mulVec (symbolicSource K) q * symbolicSource K p
    rw [h]
    simp only [Pi.smul_apply,smul_eq_mul]
    ac_rfl
  have hh:=congrArg (eval x) hp
  simpa only [map_mul,symbolicMatrixEvalPoly_ground,eval_X] using hh

theorem symbolic_matrix_image_full (A:MatThree K) (c:Fin 3→SourceField K) (z:SourceField K) (hz:z≠0)
    (h:(A.map (sourceEmbedding K)).mulVec c=z • symbolicSource K):
    A.det≠0 := by
  intro hd
  obtain ⟨a,ha,ha0⟩:=Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have hmap:sourceConstVec a ᵥ* A.map (sourceEmbedding K)=0:=by
    funext j
    have hh:=congrArg (sourceEmbedding K) (congrFun ha0 j)
    simpa [sourceConstVec,Matrix.vecMul,dotProduct,map_sum,map_mul] using hh
  have hprod:=congrArg (dotProduct (sourceConstVec a)) h
  rw [Matrix.dotProduct_mulVec,hmap,zero_dotProduct,dotProduct_smul] at hprod
  exact symbolicSource_dot_fixed_nonzero a ha ((smul_eq_zero.mp hprod.symm).resolve_left hz)

set_option pp.fullNames true
#print axioms symbolicMatrixEvalPoly_symbolic
#print axioms symbolicMatrixEvalPoly_ground
#print axioms pointwise_eigen_scalar
#print axioms symbolic_eigen_scalar
#print axioms symbolic_matrix_image_full
end M3Integration
