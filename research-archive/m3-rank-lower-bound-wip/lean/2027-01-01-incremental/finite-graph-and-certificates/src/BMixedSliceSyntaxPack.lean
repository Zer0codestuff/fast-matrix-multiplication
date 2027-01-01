import BZeroLaurentExpansionPack
import BR09ZeroSlicePack
import BMixedSliceMapsPack


/- SOURCE R09MixedSliceSyntax.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent M3R09Linear
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def mixedAtVars (i:Fin 6):P:=![M3MixedLaurent.one 0 6,varP 1,varP 2,[],[],M3MixedLaurent.minus (M3MixedLaurent.one 0 6) (varP 2)] i

def mixedParam (t:Fin 3):P:=![M3MixedLaurent.one 0 6,varP 1,varP 2] t

def mixedExpr (t:Fin 3) (i j:Fin 6):SliceExpr:=
  let p:=SliceExpr.var 0
  let q:=SliceExpr.var 1
  let r:=SliceExpr.var 2
  let a:=SliceExpr.var 3
  let b:=SliceExpr.var 4
  let c:=SliceExpr.var 5
  let d:=SliceExpr.var 6
  let e:=SliceExpr.var 7
  let f:=SliceExpr.var 8
  if t=0 then zeroExprMatrix 1 q r a b c d e f i j+
    (if j=1 then if i=3 then (1-r)*(c+f) else if i=0 then (q-1)*(1-r)*(c+f) else 0 else 0)
  else if t=1 then zeroExprMatrix p q 1 a b c d e f i j+
    (if i=1∧(j=2∨j=5) then -(q-1)*((p-1)*a+d) else 0)
  else zeroExprMatrix p 1 r a b c d e f i j+
    (if i=2∨i=5 then if j=3 then -(p-1)*b else if j=0 then (r-1)*(-(p-1)*b) else 0 else 0)

def mixedCoeffVars (t:Fin 3) (a:Fin 6):Fin 9→P:=fun i=>
  if h:i.val<3 then mixedParam (t+⟨i.val,h⟩) else if i.val=3+a.val then M3MixedLaurent.one 0 6 else []
def mixedCoeffPoly (t:Fin 3) (a b c:Fin 6):P:=exprPoly (mixedCoeffVars t a) (mixedExpr t b c)
def mixedTransformedP (t:Fin 3) (a b c:Fin 6):P:=
  basisActionP (mixedParam t) a fun i=>basisActionP (mixedParam (t+1)) b fun j=>basisActionP (mixedParam (t+2)) c fun k=>
    rotatedTensor (fun a b c=>substitute mixedAtVars (canonicalBase a b c)) t i j k

def mixedCellCheck (t:Fin 3) (a b c:Fin 6):Bool:=eqCheck (mixedTransformedP t a b c) (mixedCoeffPoly t a b c)
end M3Graph.R09Loc
