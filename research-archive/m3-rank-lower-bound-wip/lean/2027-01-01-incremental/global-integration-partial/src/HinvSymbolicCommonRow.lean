import HinvSymbolicScalarMatrix
import SymbolicConicGaugeHelpers
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A rational generic physical column ray in a fixed three-matrix
bank forces that entire bank to have one fixed physical row. This is
the elementary Hinv exceptional-group replacement for a dimension
argument on the rank-one scheme. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def literalColumnMap (V:Fin 3→MatThree K) (j:Fin 3):MatThree K :=
  fun p i=>V i p j

theorem symbolic_common_row_bank (V:Fin 3→MatThree K)
    (c f:Fin 3→SourceField K) (hf:f≠0)
    (h:∀j,((literalColumnMap V j).map (sourceEmbedding K)).mulVec c=
      f j • symbolicSource K):
    ∃ j0:Fin 3,∃ r:Fin 3→K,r≠0∧(∀i,V i=Matrix.vecMulVec ((V i).col j0) r) := by
  obtain ⟨j0,hj0⟩:=M3Pointcap.exists_nonzero_coord hf
  let A:=literalColumnMap V j0
  have hd:A.det≠0:=symbolic_matrix_image_full A c (f j0) hj0 (h j0)
  let B:=A.det⁻¹ • A.adjugate
  have hBA:B*A=1:=by
    change (A.det⁻¹ • A.adjugate)*A=1
    rw [Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,inv_mul_cancel₀ hd,one_smul]
  have hAB:A*B=1:=by
    change A*(A.det⁻¹ • A.adjugate)=1
    rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,inv_mul_cancel₀ hd,one_smul]
  let e:=sourceEmbedding K
  have hBA':B.map e*A.map e=1:=by
    rw [←Matrix.map_mul,hBA]
    exact Matrix.map_one e (map_zero e) (map_one e)
  have hc:c=f j0 • (B.map e).mulVec (symbolicSource K):=by
    have he:=congrArg ((B.map e).mulVec) (h j0)
    change (B.map e).mulVec ((A.map e).mulVec c)=_ at he
    rw [Matrix.mulVec_mulVec,hBA',Matrix.one_mulVec,Matrix.mulVec_smul] at he
    exact he
  have hscalar(j:Fin 3):∃ r:K,literalColumnMap V j=r • A:=by
    let N:=literalColumnMap V j*B
    have hn:(N.map e).mulVec (symbolicSource K)=(f j/f j0) • symbolicSource K:=by
      have hh:=h j
      rw [hc,Matrix.mulVec_smul,Matrix.mulVec_mulVec,←Matrix.map_mul] at hh
      change f j0 • (N.map e).mulVec (symbolicSource K)=f j • symbolicSource K at hh
      exact eq_div_smul_of_smul_eq (f j0) (f j) hj0 _ _ hh
    obtain ⟨r,hr⟩:=symbolic_eigen_scalar N (f j/f j0) hn
    refine ⟨r,?_⟩
    calc
      literalColumnMap V j=N*A:=by change _=(literalColumnMap V j*B)*A;rw [Matrix.mul_assoc,hBA,Matrix.mul_one]
      _=r • A:=by rw [hr,Matrix.smul_mul,Matrix.one_mul]
  choose r hr using hscalar
  have h0:r j0≠0:=by
    intro hz
    have hA0:A=0:=by simpa [A,hz] using hr j0
    exact hd (by rw [hA0];simp)
  refine ⟨j0,r,fun hz=>h0 (congrFun hz j0),?_⟩
  intro i
  ext p j
  have he:=congrFun (congrFun (hr j) p) i
  change V i p j=r j*V i p j0 at he
  exact he.trans (mul_comm _ _)

set_option pp.fullNames true
#print axioms symbolic_common_row_bank
end M3Integration
