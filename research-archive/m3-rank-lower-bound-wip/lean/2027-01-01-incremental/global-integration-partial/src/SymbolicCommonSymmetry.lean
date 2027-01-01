import SymbolicFirstTestSpace
import DenseCommonRow
import ConductorIdentities

/-! Exact joint native reciprocity makes every symbolic first
test C satisfy (C L)ᵀ=C L for the common-row second response
B_u=(L u) fᵀ. The proof uses the three slot symmetries directly. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem native_common_row_symmetry {F J:Type*} [Field F] [Fintype J] [DecidableEq J]
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) J) (h:T.BrentExact)
    (eta:Fin 3→F) (heta:eta≠0)
    (d z:J→F) (C:(Fin 3→F)→MatThree F)
    (hC:∀ u i,T.gamma (C u) i=T.maskLin eta u i*d i)
    (L:MatThree F) (f:Fin 3→F) (hf:f≠0)
    (hB:∀ u i,T.beta (Matrix.vecMulVec (L.mulVec u) f) i=T.maskLin eta u i*z i) :
    ∀ u,(C u*L).transpose=C u*L := by
  have hcompat(u v:Fin 3→F):(C u*L).mulVec v=(C v*L).mulVec u:=by
    have he:=h.conductor_compatibility eta d z C (fun u=>Matrix.vecMulVec (L.mulVec u) f) hC hB u v
    rw [Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at he
    obtain ⟨q,hq⟩:∃ q,f q≠0:=by by_contra! h;exact hf (funext h)
    funext p
    have hh:=congrFun (congrFun he p) q
    simp only [Matrix.vecMulVec_apply] at hh
    exact mul_right_cancel₀ hq hh
  intro u
  ext p q
  let ep:Fin 3→F:=Pi.single p 1
  let eq:Fin 3→F:=Pi.single q 1
  have hr(v w:Fin 3→F):Matrix.vecMul w (C v)=Matrix.vecMul v (C w):=h.conductor_reciprocity eta heta d C hC v w
  have hswap(v w x:Fin 3→F):
      dotProduct (Matrix.vecMul v (C w)) (L.mulVec x)=
        dotProduct (Matrix.vecMul x (C w)) (L.mulVec v) := by
    calc
      _=dotProduct (Matrix.vecMul w (C v)) (L.mulVec x):=by rw [hr w v]
      _=dotProduct w ((C v*L).mulVec x):=by simp only [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
      _=dotProduct w ((C x*L).mulVec v):=by rw [hcompat v x]
      _=dotProduct (Matrix.vecMul w (C x)) (L.mulVec v):=by simp only [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
      _=_:=by rw [hr x w]
  have hh:=hswap eq u ep
  rw [←Matrix.dotProduct_mulVec,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at hh
  simp [ep,eq,Matrix.mulVec_single_one,single_dotProduct,Matrix.col] at hh
  rw [←Matrix.transpose_mul] at hh
  exact hh

set_option pp.fullNames true
#print axioms native_common_row_symmetry
end M3Integration
