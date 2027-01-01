import H4ResponsePair
import HankelFourInvertibleBlock

/-! Singular common two-by-two block provides a single nonzero
source-annihilating probe killing all four native chain tests.
The witness and scalar calculation are performed over the
arbitrary coefficient field before symbolic specialization. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

def commonBlockProbe (probe:Fin 2→Fin 3→F) (lambda:Fin 2→F):Fin 3→F:=
  ∑p:Fin 2,lambda p • probe p

theorem commonBlockProbe_nonzero (probe:Fin 2→Fin 3→F)
    (hp:LinearIndependent F probe) (lambda:Fin 2→F) (hl:lambda≠0):
    commonBlockProbe probe lambda≠0 := by
  intro hz
  exact hl (funext fun p=>Fintype.linearIndependent_iff.mp hp lambda hz p)

theorem commonBlockProbe_dot (probe:Fin 2→Fin 3→F) (lambda:Fin 2→F) (x:Fin 3→F):
    dotProduct (commonBlockProbe probe lambda) x=∑p:Fin 2,lambda p*probeLin probe x p := by
  rw [commonBlockProbe,sum_dotProduct]
  simp [smul_dotProduct,smul_eq_mul,probeLin,Matrix.mulVec,Matrix.of_apply]

theorem commonBlockProbe_ann (probe:Fin 2→Fin 3→F) (lambda:Fin 2→F) (eta:Fin 3→F)
    (he:∀j,dotProduct (probe j) eta=0):
    dotProduct (commonBlockProbe probe lambda) eta=0 := by
  rw [commonBlockProbe,sum_dotProduct]
  simp [smul_dotProduct,he]

theorem left_null_scaled_column (B:Matrix (Fin 2) (Fin 2) F) (lambda:Fin 2→F)
    (hK:B.transpose.mulVec lambda=0) (j:Fin 2) (c:F) (x:Fin 3→F)
    (probe:Fin 2→Fin 3→F)
    (hCell:∀p,probeLin probe x p=c*B p j):
    dotProduct (commonBlockProbe probe lambda) x=0 := by
  rw [commonBlockProbe_dot]
  have hb:∑p:Fin 2,lambda p*B p j=0:=by
    have hh:=congrFun hK j
    simpa [Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm] using hh
  calc
    _=c*(∑p:Fin 2,lambda p*B p j):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [hCell]
      ring
    _=0:=by rw [hb,mul_zero]

theorem matched_native_singular_probe
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (eta:Fin 3→F) (probe:Fin 2→Fin 3→F)
    (hp:LinearIndependent F probe) (he:∀j,dotProduct (probe j) eta=0)
    (r:Fin 7→Fin 3→F) (G:MatThree F) (c0 c1 c2:Fin 3→F)
    (B:Matrix (Fin 2) (Fin 2) F) (hB:B.det=0)
    (hResp:∀i,∃a b:F,chainResponsePair T eta probe r G c0 c1 c2 i=(a • B,b • B)):
    ∃ f:Fin 3→F,f≠0∧dotProduct f eta=0∧
      ∀i k j,dotProduct f ((T.V i*chainNormal r G c0 c1 c2 k j*T.U i).mulVec eta)=0 := by
  obtain ⟨lambda,hlam,hK⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr (show B.transpose.det=0 by rw [Matrix.det_transpose,hB])
  refine ⟨commonBlockProbe probe lambda,commonBlockProbe_nonzero probe hp lambda hlam,
    commonBlockProbe_ann probe lambda eta he,?_⟩
  intro i k j
  obtain ⟨alpha,beta,hResp⟩:=hResp i
  fin_cases k
  · change dotProduct (commonBlockProbe probe lambda)
      ((T.V i*chainNormal r G c0 c1 c2 0 j*T.U i).mulVec eta)=0
    exact left_null_scaled_column B lambda hK j alpha _ probe (fun p=>
      congrFun (congrFun (congrArg Prod.fst hResp) p) j)
  · change dotProduct (commonBlockProbe probe lambda)
      ((T.V i*chainNormal r G c0 c1 c2 1 j*T.U i).mulVec eta)=0
    exact left_null_scaled_column B lambda hK j beta _ probe (fun p=>
      congrFun (congrFun (congrArg Prod.snd hResp) p) j)

set_option pp.fullNames true
#print axioms commonBlockProbe_nonzero
#print axioms commonBlockProbe_dot
#print axioms commonBlockProbe_ann
#print axioms left_null_scaled_column
#print axioms matched_native_singular_probe
end M3Integration
