import BR09PolyCorePack
import KoszulFive


/- SOURCE R09CaseSpec.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent M3Native
structure RowOp where
  mode:Fin 3
  dest:Fin 6
  src:Fin 6
  weight:P
def applyOp (f:PTensor) (op:RowOp):PTensor:=
  fun a b c=>if op.mode=0 then
    if a=op.dest then plus (f a b c) (times op.weight (f op.src b c)) else f a b c
  else if op.mode=1 then
    if b=op.dest then plus (f a b c) (times op.weight (f a op.src c)) else f a b c
  else if c=op.dest then plus (f a b c) (times op.weight (f a b op.src)) else f a b c

def canonicalOps (a b:P):List RowOp:=[
  ⟨0,4,5,one 0 6⟩,⟨0,1,2,one 0 6⟩,⟨0,3,5,b⟩,⟨1,1,2,one 0 6⟩,
  ⟨2,1,2,one 0 6⟩,⟨0,0,1,one 0 6⟩,⟨0,0,2,b⟩,⟨0,4,3,one 0 6⟩,⟨0,3,1,a⟩,⟨0,5,2,one 0 6⟩]
def applyOps (f:PTensor) (L:List RowOp):PTensor:=L.foldl applyOp f

structure CaseSpec where
  pars:Array P
  shears:Array P
  a:P
  b:P
  op:Bool
  rot:Fin 3
  drop:Fin 6
  w:Array Bool
  rows:Array (Fin 60)
  cols:Array (Fin 60)
  units:List (Fin 12)

def caseVar (s:CaseSpec) (i:Fin 6):P:=
  if i.val<3 then s.pars[i.val]?.getD [] else s.shears[i.val-3]?.getD []
def droppedKeep (d:Fin 6) (i:Fin 5):Fin 6:=
  ⟨if i.val<d.val then i.val else i.val+1,by split_ifs <;> omega⟩
def caseTensor (s:CaseSpec) (base:PTensor):PTensor:=
  let f:PTensor:=fun a b c=>substitute (caseVar s) (base a b c)
  rotatedTensor (if s.op then applyOps f (canonicalOps s.a s.b) else f) s.rot
def caseProjected (s:CaseSpec) (base:PTensor) (a:Fin 5) (b c:Fin 6):P:=
  let f:=caseTensor s base
  let p:=f (droppedKeep s.drop a) b c
  if s.w[a.val]?.getD false then plus p (f s.drop b c) else p

def pairs :Array Pair5:=#[pair5 0 1 (by decide),pair5 0 2 (by decide),pair5 0 3 (by decide),pair5 0 4 (by decide),pair5 1 2 (by decide),pair5 1 3 (by decide),pair5 1 4 (by decide),pair5 2 3 (by decide),pair5 2 4 (by decide),pair5 3 4 (by decide)]
def triples :Array Triple5:=#[⟨(0,1,2),by decide⟩,⟨(0,1,3),by decide⟩,⟨(0,1,4),by decide⟩,⟨(0,2,3),by decide⟩,⟨(0,2,4),by decide⟩,⟨(0,3,4),by decide⟩,⟨(1,2,3),by decide⟩,⟨(1,2,4),by decide⟩,⟨(1,3,4),by decide⟩,⟨(2,3,4),by decide⟩]
def rowIndex (s:CaseSpec) (i:Fin 55):Triple5×Fin 6:=
  let r:=s.rows[i.val]?.getD 0
  (triples[r.val/6]?.getD ⟨(0,1,2),by decide⟩,⟨r.val%6,Nat.mod_lt _ (by decide)⟩)
def colIndex (s:CaseSpec) (i:Fin 55):Pair5×Fin 6:=
  let r:=s.cols[i.val]?.getD 0
  (pairs[r.val/6]?.getD (pair5 0 1 (by decide)),⟨r.val%6,Nat.mod_lt _ (by decide)⟩)

def storedProject (P0:Array P) (a:Fin 5) (b c:Fin 6):P:=
  P0[36*a.val+6*b.val+c.val]?.getD []
def projectedCell (s:CaseSpec) (base:PTensor) (P0:Array P) (a:Fin 5) (b c:Fin 6):Bool:=
  eqCheck (storedProject P0 a b c) (caseProjected s base a b c)

def caseMatrix (s:CaseSpec) (P0:Array P):LMat 0 6 55:=fun i j=>
  let r:=rowIndex s i
  let q:=colIndex s j
  plus (minus (if q.1=tMH r.1 then storedProject P0 (tLo r.1) q.2 r.2 else [])
    (if q.1=tLH r.1 then storedProject P0 (tMid r.1) q.2 r.2 else []))
    (if q.1=tLM r.1 then storedProject P0 (tHi r.1) q.2 r.2 else [])
end M3Graph.R09Loc
