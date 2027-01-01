import BZeroAffineBasePack
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin


/- SOURCE R09ConstraintTransport.lean -/
namespace M3R09Linear
open M3Laurent
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def oldSlot (rev:Bool) (s:Nat):Nat:=
  if rev then ([2,1,0,3,5,4,10,9,11,7,6,8,12]:List Nat)[s]?.getD 12
  else ([0,1,2,8,9,6,7,5,11,10,4,3,12]:List Nat)[s]?.getD 12

def oldMode (rev:Bool) (t:Nat):Nat:=
  if rev then ([1,0,2]:List Nat)[t]?.getD 0 else (t+1)%3

def oldCoord (rev:Bool) (j:Nat):Nat:=
  if rev then 3*(2-j%3)+(2-j/3) else j

def paramPerm (rev:Bool):Fin 3→Fin 3:=if rev then ![2,1,0] else ![1,2,0]
def paramInv (rev:Bool):Fin 3→Fin 3:=if rev then ![2,1,0] else ![2,0,1]

def renamePoly (rev:Bool) (p:P):P:=p.map fun t=>(fun j=>t.1 (paramInv rev j),t.2)
def pullbackRow (rev:Bool) (r:R):R:=r.map fun t=>(oldCoord rev t.1,renamePoly rev t.2)

def oldConstraintSpace (rev:Bool) (s:Nat):Nat:=3*oldSlot rev (s/3)+oldMode rev (s%3)
def constraintMapFalse:List (List Nat):=[[0,1,2,3,4,5,6,7,8,9,13,14,15,3,6,9],[0,1,2,3,4,5,6,7,8,9,3,6,9,13,14,15],[0,1,2,3,4,5,6,7,8,9,3,6,9,10,11,12],[0,1,2,3,4,5,6,7,8,9,2,3,4,4,6,9],[0,1,2,3,4,5,6,7,8,9,4,6,9,2,3,4],[0,1,2,3,4,5,6,7,8,9,4,6,9,2,3,4],[0,1,2,3,4,5,6,7,8,9,2,3,4,10,11,12],[0,1,2,3,4,5,6,7,8,9,10,11,12,2,3,4],[0,1,2,3,4,5,6,7,8,9,13,14,15,2,3,4],[0,1,2,3,4,5,6,7,8,9,1,11,12,13],[0,1,2,3,4,5,6,7,0,9,10,11,12,13],[0,1,2,3,4,5,6,7,8,9,10,3,4,5,5,8,10],[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10,11,4,7],[0,1,2,3,4,5,6,7,8,9,10,3,4,5,14,15,16,5,7,10],[0,1,2,3,4,5,6,7,8,9,1,2,3,13],[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,5,8,10,3,4,5],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,5,8,10,3,4,5],[0,1,2,3,4,5,6,7,8,9,1,2,3,13],[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,5,8,10,3,4,5],[0,1,2,3,4,5,6,7,8,9,1,2,3,13],[0,1,2,3,4,5,6,7,8,9,10,3,4,5,5,8,10],[0,1,2,3,4,5,6,7,8,9,1,11,12,13],[0,1,2,3,4,5,6,7,0,9,10,11,12,13],[0,1,2,3,4,5,6,7,8,9,10,3,4,5,14,15,16,5,7,10],[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10,11,4,7],[0,1,2,3,4,5,6,7,0,9,10,11,4,7],[0,1,2,3,4,5,6,7,8,9,10,3,4,5,14,15,16,5,7,10],[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10,11,12,13],[0,1,2,3,4,5,6,7,8,9,10,3,4,5,5,8,10],[0,1,2,3,4,5,6,7,8,9,1,11,12,13],[0,1,2],[0,1,2],[0,1,2]]
def constraintMapTrue:List (List Nat):=[[1,0,7,4,9,6,3,8,5,2,12,11,10,4,3,2],[1,0,7,4,9,6,3,8,5,2,4,3,2,15,14,13],[1,0,7,4,9,6,3,8,5,2,4,3,2,12,11,10],[1,0,9,6,4,8,3,7,5,2,9,6,4,4,3,2],[1,0,9,6,4,8,3,7,5,2,4,3,2,9,6,4],[1,0,9,6,4,8,3,7,5,2,4,3,2,9,6,4],[1,0,9,6,3,8,5,2,7,4,9,6,3,15,14,13],[1,0,9,6,3,8,5,2,7,4,12,11,10,9,6,3],[1,0,9,6,3,8,5,2,7,4,15,14,13,9,6,3],[1,0,7,4,6,3,5,2,10,9,0,13,12,11],[1,0,7,5,3,6,4,2,1,9,8,13,12,11],[2,1,0,10,8,5,9,7,4,6,3,10,8,5,5,4,3],[1,0,7,4,6,3,5,2,10,9,8],[1,0,7,5,3,6,4,2,1,9,8,13,3,2],[2,1,0,10,8,5,7,4,9,6,3,10,8,5,13,12,11,5,4,3],[1,0,7,4,6,3,5,2,10,9,0,7,4,11],[1,0,7,5,3,6,4,2,10,9,8],[2,1,0,10,7,5,9,6,4,8,3,16,15,14,5,4,3,10,7,5],[2,1,0,10,7,5,9,6,4,8,3,16,15,14,5,4,3,10,7,5],[1,0,7,4,6,3,5,2,10,9,0,7,4,11],[1,0,7,5,3,6,4,2,10,9,8],[1,0,7,5,3,6,4,2,10,9,8],[2,1,0,10,7,5,9,6,4,8,3,16,15,14,5,4,3,10,7,5],[1,0,7,4,6,3,5,2,10,9,0,7,4,11],[2,1,0,10,8,5,9,7,4,6,3,10,8,5,5,4,3],[1,0,7,4,6,3,5,2,10,9,0,13,12,11],[1,0,7,5,3,6,4,2,1,9,8,13,12,11],[2,1,0,10,8,5,7,4,9,6,3,10,8,5,13,12,11,5,4,3],[1,0,7,4,6,3,5,2,10,9,8],[1,0,7,5,3,6,4,2,1,9,8,13,3,2],[1,0,7,5,3,6,4,2,1,9,8,13,3,2],[2,1,0,10,8,5,7,4,9,6,3,10,8,5,13,12,11,5,4,3],[1,0,7,4,6,3,5,2,10,9,8],[1,0,7,5,3,6,4,2,1,9,8,13,12,11],[2,1,0,10,8,5,9,7,4,6,3,10,8,5,5,4,3],[1,0,7,4,6,3,5,2,10,9,0,13,12,11],[2,1,0],[2,1,0],[2,1,0]]
def constraintMap (rev:Bool) (s k:Nat):Nat:=
  (((if rev then constraintMapTrue else constraintMapFalse)[s]?.getD [])[k]?.getD 0)

def constraintTransportCheck (rev:Bool) (s k:Nat):Bool:=
  rowEqCheck (pullbackRow rev (constraintAt s k))
    (constraintAt (oldConstraintSpace rev s) (constraintMap rev s k))
def constraintTransportSpaceCheck (rev:Bool) (s:Nat):Bool:=
  (List.range (canonicalConstraints (s/3) (s%3)).length).all (constraintTransportCheck rev s)

variable {K:Type*} [Field K]
theorem renamePoly_eval (x:Fin 3→K) (rev:Bool) (p:P):
    eval x (renamePoly rev p)=eval (fun i=>x (paramPerm rev i)) p:=by
  induction p with
  | nil=>rfl
  | cons t ts ih=>
    simp only [renamePoly,List.map_cons,eval]
    rw [show ts.map (fun t:Term 3=>(fun j=>t.1 (paramInv rev j),t.2))=renamePoly rev ts from rfl,ih]
    congr 1
    cases rev <;>simp [evalTerm,evalMon,paramPerm,paramInv,Fin.prod_univ_three] <;> (try ring) <;>simp

theorem pullbackRow_eval (x:Fin 3→K) (z:Nat→K) (rev:Bool) (r:R):
    rowEval x z (pullbackRow rev r)=rowEval (fun i=>x (paramPerm rev i)) (fun j=>z (oldCoord rev j)) r:=by
  induction r with
  | nil=>rfl
  | cons t ts ih=>
    simp only [pullbackRow,List.map_cons,rowEval,renamePoly_eval]
    rw [show ts.map (fun t:Nat×P=>(oldCoord rev t.1,renamePoly rev t.2))=pullbackRow rev ts from rfl,ih]

theorem constraint_transport_of_check (x:Fin 3→K) (z:Nat→K) (rev:Bool) (s:Nat)
    (hc:constraintTransportSpaceCheck rev s=true)
    (h:∀k,rowEval x z (constraintAt (oldConstraintSpace rev s) k)=0):
    ∀k,rowEval (fun i=>x (paramPerm rev i)) (fun j=>z (oldCoord rev j)) (constraintAt s k)=0:=by
  intro k
  by_cases hk:k<(canonicalConstraints (s/3) (s%3)).length
  · have hh:=List.all_eq_true.mp hc k (List.mem_range.mpr hk)
    have he:=rowEqCheck_sound x z hh
    rw [pullbackRow_eval,h] at he
    exact he
  · have hn:(canonicalConstraints (s/3) (s%3)).length ≤ k:=by omega
    simp [constraintAt,List.getElem?_eq_none hn,rowEval]

end M3R09Linear
#print axioms M3R09Linear.constraint_transport_of_check
