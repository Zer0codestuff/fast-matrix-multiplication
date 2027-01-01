import FourFixedReferenceFrame
import SymbolicNativeTape
import AffineQuadMDS

/-! Passive literal row references inherit three-wise independence
from the rational conic without choosing a fixed conic equation or
fixed right-side parameterization. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Foundation
open scoped Matrix BigOperators
variable {K L J:Type*} [Field K] [Field L]

theorem mapped_fixedTriple (e:K→+*L) (a b c:Fin 3→K):
    (fixedTriple a b c).map e=fixedTriple (fun j=>e (a j)) (fun j=>e (b j)) (fun j=>e (c j)) := by
  ext i j
  fin_cases j <;>rfl

theorem conic_fixed_reference_triples
    (e:K→+*L) (v:J→Fin 3→K) (t:J→L) (ht:Function.Injective t)
    (H:MatThree L) (sigma:J→L) (hS:∀j,sigma j≠0)
    (hV:∀j,H.mulVec (fun i=>e (v j i))=sigma j • affineQuad (t j)):
    ∀i j k,i≠j→i≠k→j≠k→(fixedTriple (v i) (v j) (v k)).det≠0 := by
  intro i j k hij hik hjk hd
  let P:MatThree L:=(fixedTriple (v i) (v j) (v k)).map e
  let B:=fixedTriple (affineQuad (t i)) (affineQuad (t j)) (affineQuad (t k))
  have he:H*P=B*Matrix.diagonal ![sigma i,sigma j,sigma k]:=by
    ext p q
    rw [Matrix.mul_diagonal]
    fin_cases q
    · simpa [P,B,fixedTriple,Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm] using congrFun (hV i) p
    · simpa [P,B,fixedTriple,Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm] using congrFun (hV j) p
    · simpa [P,B,fixedTriple,Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm] using congrFun (hV k) p
  have hB:B.det=(t j-t i)*(t k-t i)*(t k-t j):=by
    rw [Matrix.det_fin_three]
    simp [B,fixedTriple,affineQuad]
    ring
  have hB0:B.det≠0:=by rw [hB];exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (fun h=>hij (ht h).symm))
    (sub_ne_zero.mpr (fun h=>hik (ht h).symm))) (sub_ne_zero.mpr (fun h=>hjk (ht h).symm))
  have hP:P.det=0:=by change (e.mapMatrix (fixedTriple (v i) (v j) (v k))).det=0;rw [←RingHom.map_det,hd,map_zero]
  have hh:=congrArg Matrix.det he
  rw [Matrix.det_mul,hP,mul_zero,Matrix.det_mul,Matrix.det_diagonal] at hh
  exact mul_ne_zero hB0 (Finset.prod_ne_zero_iff.mpr (by intro l hl;fin_cases l <;> simp [hS])) hh.symm

/-- The projective gauge matching arbitrary fixed references is
available directly from the left/right rational physical gauges. -/
theorem relative_reference_eval (A H:MatThree L)
    (v:Fin 3→L) (t tau sigma:L) (htau:tau≠0) (hsig:sigma≠0)
    (u:Fin 3→L) (hV:H.mulVec v=tau • affineQuad t)
    (hU:u=sigma • A.mulVec (affineQuad t)):
    u=(sigma/tau) • (A*H).mulVec v := by
  rw [hU,←Matrix.mulVec_mulVec,hV,Matrix.mulVec_smul,smul_smul,div_mul_cancel₀ _ htau]

set_option pp.fullNames true
#print axioms mapped_fixedTriple
#print axioms conic_fixed_reference_triples
#print axioms relative_reference_eval
end M3Integration
