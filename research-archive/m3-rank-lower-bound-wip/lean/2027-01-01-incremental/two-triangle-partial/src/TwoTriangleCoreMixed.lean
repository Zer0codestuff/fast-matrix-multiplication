import TwoTriangleCoreM2
import M2ScalarStructure

/-! Native M2-scalar mixed contractions vanish exactly, using the
same weighted core identity. The H-axis is killed by every physical
2×2 probe; the scalar probe kills E,a,b,c. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "CR" => M3Foundation.TwoTriangle.coreRead
local notation "CH" => M3Foundation.TwoTriangle.hp
local notation "CE" => M3Foundation.TwoTriangle.pe
local notation "CA" => M3Foundation.TwoTriangle.sa
local notation "CB" => M3Foundation.TwoTriangle.sb
local notation "CC" => M3Foundation.TwoTriangle.sc

@[simp] theorem corePair_kills_H (p q:Fin 2):dotProduct (corePairWeight p q) (CH:Vec5 K)=0:=by
  fin_cases p <;>fin_cases q <;>simp [corePairWeight,M3Foundation.TwoTriangle.hp,dotProduct,Fin.sum_univ_succ]
@[simp] theorem coreScalar_H:dotProduct (coreScalarWeight:Vec5 K) CH=1:=by simp [coreScalarWeight,M3Foundation.TwoTriangle.hp,dotProduct,Fin.sum_univ_succ]
@[simp] theorem coreScalar_E:dotProduct (coreScalarWeight:Vec5 K) CE=0:=by simp [coreScalarWeight,M3Foundation.TwoTriangle.pe,dotProduct,Fin.sum_univ_succ]
@[simp] theorem coreScalar_a:dotProduct (coreScalarWeight:Vec5 K) CA=0:=by simp [coreScalarWeight,M3Foundation.TwoTriangle.sa,dotProduct,Fin.sum_univ_succ]
@[simp] theorem coreScalar_b:dotProduct (coreScalarWeight:Vec5 K) CB=0:=by simp [coreScalarWeight,M3Foundation.TwoTriangle.sb,dotProduct,Fin.sum_univ_succ]
@[simp] theorem coreScalar_c:dotProduct (coreScalarWeight:Vec5 K) CC=0:=by simp [coreScalarWeight,M3Foundation.TwoTriangle.sc,dotProduct,Fin.sum_univ_succ]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def coreScalarDecomposition:M2ScalarDecomposition (K:=K) (I:=Fin 10) where
  T:=D.coreM2Tape
  exact:=D.coreM2_exact
  a:=D.coreScU
  b:=D.coreScV
  c:=D.coreScW
  u₀:=by
    intro q s s' p'
    change (∑i:Fin 10,CR (D.R.U i) 1*coreM2 (CR (D.R.V i)) q s*coreM2 (CR (D.R.W i)) s' p')=0
    simp_rw [coreScalar_eval,coreM2_eval]
    change (∑i:Fin 10,coreEval coreScalarWeight (corePairWeight q s) (corePairWeight s' p') (CR (D.R.U i)) (CR (D.R.V i)) (CR (D.R.W i)))=0
    rw [D.core_weighted_eq]
    simp [coreTargetWeighted,coreEval]
  v₀:=by
    intro p q s' p'
    change (∑i:Fin 10,coreM2 (CR (D.R.U i)) p q*CR (D.R.V i) 1*coreM2 (CR (D.R.W i)) s' p')=0
    simp_rw [coreScalar_eval,coreM2_eval]
    change (∑i:Fin 10,coreEval (corePairWeight p q) coreScalarWeight (corePairWeight s' p') (CR (D.R.U i)) (CR (D.R.V i)) (CR (D.R.W i)))=0
    rw [D.core_weighted_eq]
    simp [coreTargetWeighted,coreEval]
  w₀:=by
    intro p q q' s
    change (∑i:Fin 10,coreM2 (CR (D.R.U i)) p q*coreM2 (CR (D.R.V i)) q' s*CR (D.R.W i) 1)=0
    simp_rw [coreScalar_eval,coreM2_eval]
    change (∑i:Fin 10,coreEval (corePairWeight p q) (corePairWeight q' s) coreScalarWeight (CR (D.R.U i)) (CR (D.R.V i)) (CR (D.R.W i)))=0
    rw [D.core_weighted_eq]
    simp [coreTargetWeighted,coreEval]
  uv₀:=by
    intro s' p'
    change (∑i:Fin 10,CR (D.R.U i) 1*CR (D.R.V i) 1*coreM2 (CR (D.R.W i)) s' p')=0
    simp_rw [coreScalar_eval,coreM2_eval]
    change (∑i:Fin 10,coreEval coreScalarWeight coreScalarWeight (corePairWeight s' p') (CR (D.R.U i)) (CR (D.R.V i)) (CR (D.R.W i)))=0
    rw [D.core_weighted_eq]
    simp [coreTargetWeighted,coreEval]
  vw₀:=by
    intro p q
    change (∑i:Fin 10,coreM2 (CR (D.R.U i)) p q*CR (D.R.V i) 1*CR (D.R.W i) 1)=0
    simp_rw [coreScalar_eval,coreM2_eval]
    change (∑i:Fin 10,coreEval (corePairWeight p q) coreScalarWeight coreScalarWeight (CR (D.R.U i)) (CR (D.R.V i)) (CR (D.R.W i)))=0
    rw [D.core_weighted_eq]
    simp [coreTargetWeighted,coreEval]
  wu₀:=by
    intro q s
    change (∑i:Fin 10,CR (D.R.U i) 1*coreM2 (CR (D.R.V i)) q s*CR (D.R.W i) 1)=0
    simp_rw [coreScalar_eval,coreM2_eval]
    change (∑i:Fin 10,coreEval coreScalarWeight (corePairWeight q s) coreScalarWeight (CR (D.R.U i)) (CR (D.R.V i)) (CR (D.R.W i)))=0
    rw [D.core_weighted_eq]
    simp [coreTargetWeighted,coreEval]
  scalar:=by rw [D.coreScalar_cube];exact neg_ne_zero.mpr one_ne_zero

end ExactTriangleChart
#print axioms ExactTriangleChart.coreScalarDecomposition
end M3TwoTriangle
