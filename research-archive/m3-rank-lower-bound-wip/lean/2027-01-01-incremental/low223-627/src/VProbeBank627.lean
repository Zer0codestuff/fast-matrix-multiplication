import NativeProbe627
/-! Exact sparse cancellation probes for the V-bank of the 627 chart. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

def Vprobe627 (P:Params627 K) (j:Fin 6):List (ProbeTerm627 K):=
  match j.val with
  | 0=>[(1,0,1,2,0),(1,1,0,2,0),(1,2,0,2,0)]
  | 1=>[(1,1,0,2,0),(1,2,2,2,0)]
  | 2=>[(-1,1,0,1,1),(1,1,2,1,1)]
  | 3=>[(-1,1,0,1,1),(-1,2,0,1,1),(1,2,1,1,1)]
  | 4=>[(-1,1,0,2,1),(-1*P.z10,1,0,2,2),(1,1,2,2,1),(1*P.z10,1,2,2,2)]
  | 5=>[(1,0,1,1,0),(1*P.z7,0,1,1,2),(1,1,0,1,0),(1*P.z7,1,0,1,2),(1,2,0,1,0),(1*P.z7,2,0,1,2)]
  | _=>[]

theorem Vprobe_solos627 {T:Tape730 (K:=K)} (P:ExactTable627 T)
    (j:Fin 6) (i:Fin 21) (hi:(6:Nat)≤ i.val) (hi':i.val<13):
    probe627 (Vprobe627 P.p j) (T.W i) (T.U i)=0:=by
  classical
  have hii:i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12:=by omega
  rcases hii with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try rw [P.W _ (by decide)]
  all_goals try rw [P.U _ (by decide)]
  all_goals fin_cases j <;> simp [Vprobe627,probe627,Wtable627,Utable627,
    Matrix.vecMulVec_apply,vec0,vec1,vec2,vecJ,p0_627,p1_627] <;> ring

#print axioms Vprobe_solos627
end M3Low627

