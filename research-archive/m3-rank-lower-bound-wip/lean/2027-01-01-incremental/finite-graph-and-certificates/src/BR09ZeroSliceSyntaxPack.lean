import BZeroTensorCorePack
import BR09PolyCorePack


/- SOURCE R09ZeroSliceSyntax.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
open scoped Matrix BigOperators
inductive SliceExpr where
  | var (i:Fin 9)
  | zero | one
  | plus (x y:SliceExpr)
  | minus (x y:SliceExpr)
  | neg (x:SliceExpr)
  | times (x y:SliceExpr)
instance : OfNat SliceExpr 0:=⟨.zero⟩
instance : OfNat SliceExpr 1:=⟨.one⟩
instance : Add SliceExpr:=⟨.plus⟩
instance : Sub SliceExpr:=⟨.minus⟩
instance : Neg SliceExpr:=⟨.neg⟩
instance : Mul SliceExpr:=⟨.times⟩

def exprEval {K:Type*} [Field K] (x:Fin 9→K):SliceExpr→K
  | .var i=>x i
  | .zero=>0
  | .one=>1
  | .plus a b=>exprEval x a+exprEval x b
  | .minus a b=>exprEval x a-exprEval x b
  | .neg a=>-exprEval x a
  | .times a b=>exprEval x a*exprEval x b

def exprPoly (x:Fin 9→P):SliceExpr→P
  | .var i=>x i
  | .zero=>[]
  | .one=>M3MixedLaurent.one 0 6
  | .plus a b=>M3MixedLaurent.plus (exprPoly x a) (exprPoly x b)
  | .minus a b=>M3MixedLaurent.minus (exprPoly x a) (exprPoly x b)
  | .neg a=>M3MixedLaurent.neg (exprPoly x a)
  | .times a b=>M3MixedLaurent.times (exprPoly x a) (exprPoly x b)

def zeroExprMatrix (p q r a b c d e f:SliceExpr):Matrix (Fin 6) (Fin 6) SliceExpr:=
  let D:=d-e
  let E:=q*e-f
  !![0,0,0,E,-p*q*b+p*c-E,q*b-c;
     -r*E,(p*q-p-q+p*r-r+q*r+1)*b+(-p*q+p-p*r)*c+(q-1+r)*(e-f),(-p*r+r-q*r)*b+p*r*c-r*e+r*f,-E,(p-1+q)*b-p*c+e-f,-(p-1+q)*b+p*c-e+f;
     E,(-p*q+q-q*r)*b+p*q*c-q*e+q*f,q*r*b,0,-q*b,q*b;
     0,0,0,-D,p*a-p*b+D,-a+b;
     r*D,-p*r*a+(p-1+r)*b-p*c-r*d+e-f,r*(a-b),D,-p*a+b-d,a-b;
     -D,p*a+(-p+1-r)*b+p*c+D+f,-a+r*b,0,-b,b]

def zeroExpr (i j:Fin 6):SliceExpr:=zeroExprMatrix (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) i j
variable {K:Type*} [Field K]
theorem exprPoly_eval (x:Fin 6→K) (vs:Fin 9→P) (E:SliceExpr):
    evalP x (exprPoly vs E)=exprEval (fun i=>evalP x (vs i)) E:=by
  induction E <;>simp_all [exprPoly,exprEval]

theorem zeroExpr_eval (x:Fin 9→K) (i j:Fin 6):
    exprEval x (zeroExpr i j)=zeroMatrix (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) i j:=by
  fin_cases i <;>fin_cases j <;>rfl

def zeroCoeffVars (a:Fin 6):Fin 9→P:=fun i=>
  if h:i.val<3 then varP ⟨i.val,by omega⟩ else if i.val=3+a.val then M3MixedLaurent.one 0 6 else []
def zeroCoeffPoly (a b c:Fin 6):P:=exprPoly (zeroCoeffVars a) (zeroExpr b c)


theorem zeroCoeffPoly_eval (x:Fin 6→K) (a b c:Fin 6):
    evalP x (zeroCoeffPoly a b c)=zeroMatrix (x 0) (x 1) (x 2) (e6 a 0) (e6 a 1) (e6 a 2) (e6 a 3) (e6 a 4) (e6 a 5) b c:=by
  unfold zeroCoeffPoly
  rw [exprPoly_eval,zeroExpr_eval]
  fin_cases a <;>simp [zeroCoeffVars,e6]

def zeroSpecialize (i:Fin 6):P:=if i.val<3 then varP i else []
def basisActionP (p:P) (a:Fin 6) (g:Fin 6→P):P:=
  if ha:a.val<3 then M3MixedLaurent.minus (M3MixedLaurent.times (M3MixedLaurent.minus p (M3MixedLaurent.one 0 6)) (g a)) (g ⟨a.val+3,by omega⟩)
  else g ⟨a.val-3,by omega⟩
def zeroTransformedP (a b c:Fin 6):P:=
  basisActionP (varP 0) a fun i=>basisActionP (varP 1) b fun j=>basisActionP (varP 2) c fun k=>
    substitute zeroSpecialize (canonicalBase i j k)
def zeroCellCheck (a b c:Fin 6):Bool:=eqCheck (zeroTransformedP a b c) (zeroCoeffPoly a b c)
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroCoeffPoly_eval
