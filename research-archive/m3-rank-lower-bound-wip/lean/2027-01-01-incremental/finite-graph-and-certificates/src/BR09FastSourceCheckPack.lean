import BR09FastSourceTensorPack
import BR09FastSparseCorePack


/- SOURCE R09FastSourceCheck.lean -/
namespace M3Graph.R09Loc.Fast
open M3MixedLaurent M3Native
variable {K:Type*} [Field K]

def fastProjectedCell (s:CaseSpec) (base:PTensor) (P0:Array P) (a:Fin 5) (b c:Fin 6):Bool:=
  fastEq (sortedPack (storedProject P0 a b c)) (fastCaseProjected s base a b c)
theorem fastProjectedCell_sound (x:Fin 6→K) (s:CaseSpec) (base:PTensor) (P0:Array P)
    (a:Fin 5) (b c:Fin 6) (h:fastProjectedCell s base P0 a b c=true):
    evalP x (storedProject P0 a b c)=evalP x (caseProjected s base a b c):=by
  have hh:=fastEq_sound x h
  simpa [eval_sortedPack,fastCaseProjected_eval] using hh

/-- The fixed ten triples by ten pairs incidence is checked once in
the kernel, instead of redoing structure equality in all 54,450 cells. -/
def faceEntriesRaw : Array (Array (List (Fin 5×Bool))) := #[
#[[(2,false)],[(1,true)],[],[],[(0,false)],[],[],[],[],[]],
#[[(3,false)],[],[(1,true)],[],[],[(0,false)],[],[],[],[]],
#[[(4,false)],[],[],[(1,true)],[],[],[(0,false)],[],[],[]],
#[[],[(3,false)],[(2,true)],[],[],[],[],[(0,false)],[],[]],
#[[],[(4,false)],[],[(2,true)],[],[],[],[],[(0,false)],[]],
#[[],[],[(4,false)],[(3,true)],[],[],[],[],[],[(0,false)]],
#[[],[],[],[],[(3,false)],[(2,true)],[],[(1,false)],[],[]],
#[[],[],[],[],[(4,false)],[],[(2,true)],[],[(1,false)],[]],
#[[],[],[],[],[],[(4,false)],[(3,true)],[],[],[(1,false)]],
#[[],[],[],[],[],[],[],[(4,false)],[(3,true)],[(2,false)]]
]
def faceEntries (i j:Nat):List (Fin 5×Bool):=
  (faceEntriesRaw[i]?.getD #[])[j]?.getD []
def faceEntriesDirect (i j:Fin 10):List (Fin 5×Bool):=
  let r:=triples[i.val]?.getD ⟨(0,1,2),by decide⟩
  let q:=pairs[j.val]?.getD (pair5 0 1 (by decide))
  (if q=tMH r then [(tLo r,false)] else [])++
  (if q=tLH r then [(tMid r,true)] else [])++
  (if q=tLM r then [(tHi r,false)] else [])
theorem faceEntries_correct : ∀i j:Fin 10,faceEntries i.val j.val=faceEntriesDirect i j:=by decide

def fastCaseMatrix (s:CaseSpec) (P0:Array P) (i j:Fin 55):FastPoly:=
  let r:=s.rows[i.val]?.getD 0
  let q:=s.cols[j.val]?.getD 0
  fastSum ((faceEntries (r.val/6) (q.val/6)).map fun t=>
    let p:=sortedPack (storedProject P0 t.1 ⟨q.val%6,Nat.mod_lt _ (by decide)⟩ ⟨r.val%6,Nat.mod_lt _ (by decide)⟩)
    if t.2 then Fast.neg p else p)

theorem fastCaseMatrix_eval (x:Fin 6→K) (s:CaseSpec) (P0:Array P) (i j:Fin 55):
    fastEval x (fastCaseMatrix s P0 i j)=evalP x (caseMatrix s P0 i j):=by
  let r:=s.rows[i.val]?.getD 0
  let q:=s.cols[j.val]?.getD 0
  have hr:r.val/6<10:=by omega
  have hq:q.val/6<10:=by omega
  have he:=faceEntries_correct ⟨r.val/6,hr⟩ ⟨q.val/6,hq⟩
  change fastEval x (fastSum ((faceEntries (r.val/6) (q.val/6)).map fun t=>
    let p:=sortedPack (storedProject P0 t.1 ⟨q.val%6,Nat.mod_lt _ (by decide)⟩ ⟨r.val%6,Nat.mod_lt _ (by decide)⟩)
    if t.2 then Fast.neg p else p))=_
  rw [he]
  unfold faceEntriesDirect caseMatrix rowIndex colIndex
  dsimp only [r,q]
  split_ifs <;>simp [fastSum,mergeAdd_eval,eval_neg,sub_eq_add_neg,add_assoc,r,q]
def fastTableRowCheck (C:CaseData) (R:Fin 55→SparseRow) (i:Fin 55):Bool:=
  (List.finRange 55).all fun j=>fastEq (sparseCoeff j (R i)) (fastCaseMatrix C.spec C.projected i j)
theorem fastTable_eval (C:CaseData) (R:Fin 55→SparseRow) (h:∀i,fastTableRowCheck C R i=true)
    (x:Fin 6→K) (i j:Fin 55):sparseEval x j (R i)=evalP x (caseMatrix C.spec C.projected i j):=by
  have hh:=fastEq_sound x (List.all_eq_true.mp (h i) j (by simp))
  rw [sparseCoeff_eval,fastCaseMatrix_eval] at hh
  exact hh

end M3Graph.R09Loc.Fast
#print axioms M3Graph.R09Loc.Fast.fastProjectedCell_sound
#print axioms M3Graph.R09Loc.Fast.fastTable_eval
