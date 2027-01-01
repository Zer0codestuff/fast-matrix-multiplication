import BR09OldDataCorePack
import BR09ResidualKoszulPack
import BR09FastSourceCheckPack


/- SOURCE R09OriginalCore.lean -/
namespace M3Graph.R09
open M3MixedLaurent M3Native
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def kept (i:Fin 5):Fin 6:=⟨if i.val<3 then i.val else i.val+1,by split_ifs <;> omega⟩
def projected (j:Fin 5) (u v:Fin 6):Poly 3 3:=if j=0 then plus (original 0 v u) (original 3 v u) else original (kept j) v u

def rowOrder:Array Nat:=#[59,57,23,29,58,35,33,21,27,31,34,51,52,56,54,47,41,39,45,50,48,28,22,26,20,32,30,40,46,43,37,44,38,42,36,24,18,5,11,17,16,10,9,3,15,13,2,19,6,12,7,25,49,53,14,55,8,1,4,0]
def colOrder:Array Nat:=#[53,58,11,50,44,23,54,16,22,57,14,41,32,43,42,48,29,34,40,31,30,8,17,7,10,13,12,26,35,36,33,25,28,24,27,6,9,20,5,21,2,49,19,4,51,39,1,15,0,3,18,37,38,45,46,47,52,55,56,59]
def pairs:Array Pair5:=#[pair5 0 1 (by decide),pair5 0 2 (by decide),pair5 0 3 (by decide),pair5 0 4 (by decide),pair5 1 2 (by decide),pair5 1 3 (by decide),pair5 1 4 (by decide),pair5 2 3 (by decide),pair5 2 4 (by decide),pair5 3 4 (by decide)]
def triples:Array Triple5:=#[⟨(0,1,2),by decide⟩,⟨(0,1,3),by decide⟩,⟨(0,1,4),by decide⟩,⟨(0,2,3),by decide⟩,⟨(0,2,4),by decide⟩,⟨(0,3,4),by decide⟩,⟨(1,2,3),by decide⟩,⟨(1,2,4),by decide⟩,⟨(1,3,4),by decide⟩,⟨(2,3,4),by decide⟩]
def rowIndex (i:Fin 60):Triple5×Fin 6:=
  let r:=rowOrder[i.val]?.getD 0
  (triples[r/6]?.getD ⟨(0,1,2),by decide⟩,⟨r%6,Nat.mod_lt _ (by decide)⟩)
def colIndex (i:Fin 60):Pair5×Fin 6:=
  let c:=colOrder[i.val]?.getD 0
  (pairs[c/6]?.getD (pair5 0 1 (by decide)),⟨c%6,Nat.mod_lt _ (by decide)⟩)

def direct: LMat 3 3 60:=fun i j=>
  let r:=rowIndex i;let q:=colIndex j
  plus (minus (if q.1=tMH r.1 then projected (tLo r.1) r.2 q.2 else [])
    (if q.1=tLH r.1 then projected (tMid r.1) r.2 q.2 else []))
    (if q.1=tLM r.1 then projected (tHi r.1) r.2 q.2 else [])

/-- Same exact signed face incidence as the already verified ordinary
CaseSpec checker. Keep Laurent monomials (including negative exponents),
without using the positive-prime polynomial representation. -/
def oldFaceSum : List (Poly 3 3)→Poly 3 3
  | []=>[]
  | p::ps=>plus p (oldFaceSum ps)
def directCompact : LMat 3 3 60:=fun i j=>
  let r:=rowOrder[i.val]?.getD 0
  let q:=colOrder[j.val]?.getD 0
  oldFaceSum ((M3Graph.R09Loc.Fast.faceEntries (r/6) (q/6)).map fun t=>
    let p:=projected t.1 ⟨r%6,Nat.mod_lt _ (by decide)⟩ ⟨q%6,Nat.mod_lt _ (by decide)⟩
    if t.2 then neg p else p)
theorem oldRowOrderBound:∀i:Fin 60,rowOrder[i.val]?.getD 0<60:=by decide
theorem oldColOrderBound:∀i:Fin 60,colOrder[i.val]?.getD 0<60:=by decide

variable {K:Type*} [Field K]
theorem directCompact_eval (x y:Fin 3→K) (i j:Fin 60):
    eval x y (directCompact i j)=eval x y (direct i j):=by
  let r:=rowOrder[i.val]?.getD 0
  let q:=colOrder[j.val]?.getD 0
  have hr:r/6<10:=by have hh:=oldRowOrderBound i;change r<60 at hh;omega
  have hq:q/6<10:=by have hh:=oldColOrderBound j;change q<60 at hh;omega
  have he:=M3Graph.R09Loc.Fast.faceEntries_correct ⟨r/6,hr⟩ ⟨q/6,hq⟩
  change eval x y (oldFaceSum ((M3Graph.R09Loc.Fast.faceEntries (r/6) (q/6)).map fun t=>
    let p:=projected t.1 ⟨r%6,Nat.mod_lt _ (by decide)⟩ ⟨q%6,Nat.mod_lt _ (by decide)⟩
    if t.2 then neg p else p))=_
  rw [he]
  have htr: M3Graph.R09Loc.triples=triples:=rfl
  have hpa: M3Graph.R09Loc.pairs=pairs:=rfl
  unfold M3Graph.R09Loc.Fast.faceEntriesDirect direct rowIndex colIndex
  rw [htr,hpa]
  dsimp only [r,q]
  split_ifs <;>simp [oldFaceSum,eval_plus,eval_minus,eval_neg,sub_eq_add_neg,add_assoc,eval]

def initialRowsCheckSlow (L:List (Fin 60)):Bool:=L.all fun i=>(List.finRange 60).all fun j=>eqCheck (stage0 i j) (direct i j)
def initialRowsCheck (L:List (Fin 60)):Bool:=L.all fun i=>(List.finRange 60).all fun j=>eqCheck (stage0 i j) (directCompact i j)

def projectedTensor (x y:Fin 3→K):Fin 5→Matrix (Fin 6) (Fin 6) K:=fun j u v=>eval x y (projected j u v)

theorem direct_eval (x y:Fin 3→K):
    evalMat x y direct=(residualKoszul (projectedTensor x y)).submatrix rowIndex colIndex:=by
  ext i j
  change eval x y (direct i j)=residualKoszul (projectedTensor x y) (rowIndex i) (colIndex j)
  simp only [direct,residualKoszul,eval_plus,eval_minus,projectedTensor]
  split_ifs <;> rfl

end M3Graph.R09
#print axioms M3Graph.R09.direct_eval
