import TwoTriangleCoreEvaluation
import DyadTwoDimensional

/-! The exact projected native tensor is M₂ plus a nonzero scalar.
The sign on the E coordinate is incorporated into the physical
00 entry; the H coordinate is the literal q, whose cube is −1. -/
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

def corePairWeight (i j:Fin 2):Vec5 K:=
  if i=0 then (if j=0 then ![-1,-1,0,0,0] else ![0,0,1,0,0])
  else (if j=0 then ![0,0,0,1,0] else ![0,0,0,0,1])

def coreScalarWeight:Vec5 K:=![0,1,0,0,0]

def coreM2 (v:Vec5 K):Mat2 K:=!![-(v 0+v 1),v 2;v 3,v 4]

theorem coreM2_eval (v:Vec5 K) (i j:Fin 2):coreM2 v i j=dotProduct (corePairWeight i j) v:=by
  fin_cases i <;>fin_cases j <;>simp [coreM2,corePairWeight,dotProduct,Fin.sum_univ_succ] <;>ring

theorem coreScalar_eval (v:Vec5 K):v 1=dotProduct coreScalarWeight v:=by
  simp [coreScalarWeight,dotProduct,Fin.sum_univ_succ]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def coreM2Tape:MatrixTape K (Fin 2) (Fin 2) (Fin 2) (Fin 10):=
  ⟨fun i=>coreM2 (CR (D.R.U i)),fun i=>coreM2 (CR (D.R.V i)),fun i=>coreM2 (CR (D.R.W i))⟩

set_option maxHeartbeats 1000000 in
theorem coreM2_exact:D.coreM2Tape.BrentExact:=by
  classical
  intro p q q' s s' p'
  change (∑i:Fin 10,coreM2 (CR (D.R.U i)) p q*coreM2 (CR (D.R.V i)) q' s*coreM2 (CR (D.R.W i)) s' p')=_
  simp_rw [coreM2_eval]
  change (∑i:Fin 10,coreEval (corePairWeight p q) (corePairWeight q' s) (corePairWeight s' p') (CR (D.R.U i)) (CR (D.R.V i)) (CR (D.R.W i)))=_
  rw [D.core_weighted_eq]
  fin_cases p <;>fin_cases q <;>fin_cases q' <;>fin_cases s <;>fin_cases s' <;>fin_cases p' <;>
    simp [coreTargetWeighted,coreEval,corePairWeight,dotProduct,Fin.sum_univ_succ,M3Foundation.TwoTriangle.hp,M3Foundation.TwoTriangle.pe,M3Foundation.TwoTriangle.sa,M3Foundation.TwoTriangle.sb,M3Foundation.TwoTriangle.sc]

def coreScU (i:Fin 10):K:=CR (D.R.U i) 1
def coreScV (i:Fin 10):K:=CR (D.R.V i) 1
def coreScW (i:Fin 10):K:=CR (D.R.W i) 1

theorem coreScalar_cube:(∑i:Fin 10,D.coreScU i*D.coreScV i*D.coreScW i)=-(1:K):=by
  unfold coreScU coreScV coreScW
  simp_rw [coreScalar_eval]
  change (∑i:Fin 10,coreEval coreScalarWeight coreScalarWeight coreScalarWeight (CR (D.R.U i)) (CR (D.R.V i)) (CR (D.R.W i)))=_
  rw [D.core_weighted_eq]
  simp [coreTargetWeighted,coreEval,coreScalarWeight,dotProduct,Fin.sum_univ_succ,M3Foundation.TwoTriangle.hp,M3Foundation.TwoTriangle.pe,M3Foundation.TwoTriangle.sa,M3Foundation.TwoTriangle.sb,M3Foundation.TwoTriangle.sc]

end ExactTriangleChart
#print axioms ExactTriangleChart.coreM2_exact
#print axioms ExactTriangleChart.coreScalar_cube
end M3TwoTriangle
