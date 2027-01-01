import BOffPolyDefsPack
import BR09MergeKeyPack


/- SOURCE AllOffdiagExprFast.lean -/
namespace M3AllOffdiag
open scoped BigOperators
open M3Graph.R09Loc.Fast

/-- Direct normalized polynomial arithmetic, with the exact positive
prime keys and evaluation-preserving sorted merges already kernel proven.
The terminal formulas are evaluated in this type, not expanded into a
giant repeated arithmetic AST. No ring axioms are asserted for syntax. -/
structure EPoly where
  packed : FastPoly

def EPoly.constant (c:ℤ):EPoly:=⟨if c=0 then [] else [(keyOf (fun _=>0),c)]⟩
def EPoly.var (i:Fin 6):EPoly:=⟨[(keyOf (fun j=>if i=j then 1 else 0),1)]⟩
instance : Add EPoly:=⟨fun a b=>⟨mergeAdd a.packed b.packed⟩⟩
instance : Mul EPoly:=⟨fun a b=>⟨mergeMul a.packed b.packed⟩⟩
instance : Neg EPoly:=⟨fun a=>⟨M3Graph.R09Loc.Fast.neg a.packed⟩⟩
instance : Sub EPoly:=⟨fun a b=>a + -b⟩
instance (n:Nat):OfNat EPoly n:=⟨EPoly.constant n⟩
def ePow (a:EPoly):Nat→EPoly
  | 0=>1
  | n+1=>a*ePow a n
instance : Pow EPoly Nat:=⟨ePow⟩

variable {K:Type*} [Field K]
def evalE (x:Fin 6→K) (f:EPoly):K:=fastEval x f.packed
@[simp] theorem evalE_const (x:Fin 6→K) (c:ℤ):evalE x (EPoly.constant c)=(c:K):=by
  by_cases hc:c=0 <;>simp [evalE,EPoly.constant,hc,fastEval,termEval,keyEval_of]
@[simp] theorem evalE_var (x:Fin 6→K) (i:Fin 6):evalE x (EPoly.var i)=x i:=by
  simp [evalE,EPoly.var,fastEval,termEval,keyEval_of,Finset.prod_eq_single i,Ne.symm]
@[simp] theorem evalE_zero (x:Fin 6→K):evalE x 0=0:=by
  change evalE x (EPoly.constant 0)=0
  simp
@[simp] theorem evalE_one (x:Fin 6→K):evalE x 1=1:=by
  change evalE x (EPoly.constant 1)=1
  simp
@[simp] theorem evalE_add (x:Fin 6→K) (a b:EPoly):evalE x (a+b)=evalE x a+evalE x b:=
  mergeAdd_eval x _ _
@[simp] theorem evalE_mul (x:Fin 6→K) (a b:EPoly):evalE x (a*b)=evalE x a*evalE x b:=
  mergeMul_eval x _ _
@[simp] theorem evalE_neg (x:Fin 6→K) (a:EPoly):evalE x (-a)=-evalE x a:=
  M3Graph.R09Loc.Fast.eval_neg x _
@[simp] theorem evalE_sub (x:Fin 6→K) (a b:EPoly):evalE x (a-b)=evalE x a-evalE x b:=by
  change evalE x (a + -b)=_
  rw [evalE_add,evalE_neg,sub_eq_add_neg]
@[simp] theorem evalE_pow (x:Fin 6→K) (a:EPoly) (n:Nat):evalE x (a^n)=evalE x a^n:=by
  induction n with
  | zero=>change evalE x (1:EPoly)=(evalE x a)^0;simp
  | succ n ih=>change evalE x (a*ePow a n)=_;rw [evalE_mul,show evalE x (ePow a n)=evalE x a^n from ih,pow_succ']

def compileE (f:EPoly):FastPoly:=f.packed
theorem compileE_sound (x:Fin 6→K) (f:EPoly):fastEval x (compileE f)=evalE x f:=rfl

def evalMatE (x:Fin 6→K) (A:Mat3 EPoly):Mat3 K:=fun i j=>evalE x (A i j)

theorem evalMul3 (x:Fin 6→K) (A B:Mat3 EPoly):
    evalMatE x (mul3 A B)=mul3 (evalMatE x A) (evalMatE x B):=by
  funext i j;simp [evalMatE,mul3]
theorem evalTr3 (x:Fin 6→K) (A:Mat3 EPoly):
    evalMatE x (tr3 A)=tr3 (evalMatE x A):=rfl
theorem evalDet3 (x:Fin 6→K) (A:Mat3 EPoly):evalE x (det3 A)=det3 (evalMatE x A):=by simp [det3,evalMatE]
theorem evalAdj3 (x:Fin 6→K) (A:Mat3 EPoly):evalMatE x (adj3 A)=adj3 (evalMatE x A):=by
  funext i j;fin_cases i <;>fin_cases j <;>simp [evalMatE,adj3]
theorem evalAdj3_apply (x:Fin 6→K) (A:Mat3 EPoly) (i j:Fin 3):
    evalE x (adj3 A i j)=adj3 (evalMatE x A) i j:=
  congrFun (congrFun (evalAdj3 x A) i) j
theorem eval_entry (x:Fin 6→K) (i j:Fin 3):evalE x (entry i j)=entry i j:=by simp [entry,apply_ite]
theorem eval_th (x:Fin 6→K) (a:Fin 4) (v:EPoly):evalE x (th a v)=th a (evalE x v):=by
  cases he:isExtra a <;>simp [th,he]
theorem eval_diff (x:Fin 6→K) (i j:Fin 3):evalE x (diff3 i j)=diff3 i j:=by
  fin_cases i <;>fin_cases j <;>simp [diff3]
theorem eval_dyad (x:Fin 6→K) (e:Bool) (j:Fin 3):evalMatE x (dyad e j)=dyad e j:=by
  funext i k;simp [evalMatE,dyad,eval_diff]
theorem eval_shearB (x:Fin 6→K) (e:Bool) (a:Fin 4) (v:EPoly):
    evalMatE x (shearB e a v)=shearB e a (evalE x v):=by
  funext i j;simp [evalMatE,shearB,eval_entry,eval_th]
theorem eval_shearA (x:Fin 6→K) (e:Bool) (a:Fin 4) (v:EPoly):
    evalMatE x (shearA e a v)=shearA e a (evalE x v):=by
  funext i j;simp [evalMatE,shearA,eval_entry,eval_th]
theorem eval_baseW (x:Fin 6→K) (e:Bool) (t:Fin 3) (p:EPoly):
    evalMatE x (baseW e t p)=baseW e t (evalE x p):=by
  cases e <;>fin_cases t <;>funext i j <;>fin_cases i <;>fin_cases j <;>simp [evalMatE,baseW]
theorem eval_mixedQ (x:Fin 6→K) (e:Bool) (t:Fin 3) (p:EPoly) (a b:Fin 4) (u v:EPoly):
    evalMatE x (mixedQ e t p a b u v)=mixedQ e t (evalE x p) a b (evalE x u) (evalE x v):=by
  simp [mixedQ,evalMul3,evalTr3,eval_shearB,eval_baseW,eval_shearA]
theorem eval_mixedD (x:Fin 6→K) (e:Bool) (a b:Fin 4) (u v:EPoly) (j:Fin 3):
    evalMatE x (mixedD e a b u v j)=mixedD e a b (evalE x u) (evalE x v) j:=by
  simp [mixedD,evalMul3,evalTr3,eval_shearB,eval_dyad,eval_shearA]
theorem eval_delta (x:Fin 6→K) (D:Fin 3→Mat3 EPoly):evalMatE x (delta D)=delta (fun j=>evalMatE x (D j)):=rfl
theorem eval_elimination (x:Fin 6→K) (Q:Mat3 EPoly) (D:Fin 3→Mat3 EPoly):
    evalMatE x (eliminateDiag Q D)=eliminateDiag (evalMatE x Q) (fun j=>evalMatE x (D j)):=by
  funext i j
  simp only [evalMatE,eliminateDiag,evalE_sub,evalE_add,evalE_mul]
  rw [evalDet3,eval_delta]
  simp only [evalAdj3_apply,eval_delta]
theorem eval_Y (x:Fin 6→K) (e:Bool) (t:Fin 3) (p:EPoly) (a b:Fin 4) (u v:EPoly):
    evalMatE x (Y e t p a b u v)=Y e t (evalE x p) a b (evalE x u) (evalE x v):=by
  simp [Y,eval_elimination,eval_mixedQ,eval_mixedD]
theorem eval_cubic (x:Fin 6→K) (A B C:Mat3 EPoly):evalE x (cubicOffdiag A B C)=cubicOffdiag (evalMatE x A) (evalMatE x B) (evalMatE x C):=by
  simp [cubicOffdiag,evalMatE]
theorem eval_terminal (x:Fin 6→K) (e:Bool) (a b c:Fin 4) (p u v w:EPoly):
    evalE x (terminalPoly e a b c p u v w)=terminalPoly e a b c (evalE x p) (evalE x u) (evalE x v) (evalE x w):=by
  simp [terminalPoly,eval_cubic,eval_Y]

def exprTerminalCheck (e:Bool) (a b c:Fin 4):Bool:=
  (compileE (terminalPoly e a b c (EPoly.var 0) (EPoly.var 1) (EPoly.var 2) (EPoly.var 3))).isEmpty
theorem exprTerminalCheck_sound (e:Bool) (a b c:Fin 4) (h:exprTerminalCheck e a b c=true) (p u v w:K):
    terminalPoly e a b c p u v w=0:=by
  let f:=terminalPoly e a b c (EPoly.var 0) (EPoly.var 1) (EPoly.var 2) (EPoly.var 3)
  have he:compileE f=[]:=by
    change (compileE f).isEmpty=true at h
    cases hz:compileE f <;>simp_all
  have hh:=compileE_sound (![p,u,v,w,0,0]:Fin 6→K) f
  rw [he] at hh
  change (0:K)=evalE ![p,u,v,w,0,0] f at hh
  unfold f at hh
  rw [eval_terminal] at hh
  simpa using hh.symm
end M3AllOffdiag
#print axioms M3AllOffdiag.compileE_sound
#print axioms M3AllOffdiag.exprTerminalCheck_sound
