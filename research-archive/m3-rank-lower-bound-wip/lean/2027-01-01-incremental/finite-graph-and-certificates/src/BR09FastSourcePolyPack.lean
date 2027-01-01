import BR09MergeKeyPack
import BR09CaseSpecPack


/- SOURCE R09FastSourcePoly.lean -/
namespace M3Graph.R09Loc.Fast
open M3MixedLaurent
open scoped BigOperators
variable {K:Type*} [Field K]

/-- Direct polynomial substitution in the positive prime-key algebra.
No intermediate expanded mixed Laurent syntax is constructed. -/
def sortedPack (p:P):FastPoly:=sortPoly (pack p)
def fastConst (c:ℤ):FastPoly:=if c=0 then [] else [(keyOf (fun _=>0),c)]
def fastOne:FastPoly:=fastConst 1
def fastPower (p:FastPoly):Nat→FastPoly
  | 0=>fastOne
  | n+1=>mergeMul p (fastPower p n)
def fastProd : List FastPoly→FastPoly
  | []=>fastOne
  | p::ps=>mergeMul p (fastProd ps)
def fastSum : List FastPoly→FastPoly
  | []=>[]
  | p::ps=>mergeAdd p (fastSum ps)

@[simp] theorem eval_fastNil (x:Fin 6→K):fastEval x []=0:=rfl
@[simp] theorem eval_sortedPack (x:Fin 6→K) (p:P):
    fastEval x (sortedPack p)=evalP x p:=by
  simp [sortedPack,sortPoly_eval,eval_pack]
@[simp] theorem eval_fastConst (x:Fin 6→K) (c:ℤ):fastEval x (fastConst c)=(c:K):=by
  by_cases hc:c=0 <;>simp [fastConst,hc,fastEval,termEval,keyEval_of]
@[simp] theorem eval_fastOne (x:Fin 6→K):fastEval x fastOne=1:=by simp [fastOne]
@[simp] theorem eval_fastPower (x:Fin 6→K) (p:FastPoly) (n:Nat):
    fastEval x (fastPower p n)=fastEval x p^n:=by
  induction n with
  | zero=>simp [fastPower]
  | succ n ih=>simp [fastPower,mergeMul_eval,ih,pow_succ']
@[simp] theorem eval_fastProd (x:Fin 6→K) (p:List FastPoly):
    fastEval x (fastProd p)=(p.map (fastEval x)).prod:=by
  induction p with
  | nil=>simp [fastProd]
  | cons p ps ih=>simp [fastProd,mergeMul_eval,ih]
@[simp] theorem eval_fastSum (x:Fin 6→K) (p:List FastPoly):
    fastEval x (fastSum p)=(p.map (fastEval x)).sum:=by
  induction p with
  | nil=>rfl
  | cons p ps ih=>simp [fastSum,mergeAdd_eval,ih]

def fastSubstituteTerm (v:Fin 6→P) (t:Term 0 6):FastPoly:=
  mergeMul (fastConst t.2) (fastProd ((List.finRange 6).map fun i=>fastPower (sortedPack (v i)) (t.1.2 i)))
def fastSubstitute (v:Fin 6→P) (p:P):FastPoly:=fastSum (p.map (fastSubstituteTerm v))
theorem fastSubstituteTerm_eval (x:Fin 6→K) (v:Fin 6→P) (t:Term 0 6):
    fastEval x (fastSubstituteTerm v t)=evalP x (substituteTerm v t):=by
  have he:(fastEval x ∘ fun i:Fin 6=>fastPower (sortedPack (v i)) (t.1.2 i))=
      (evalP x ∘ fun i:Fin 6=>powerP (v i) (t.1.2 i)):=by
    funext i;simp
  simp [fastSubstituteTerm,substituteTerm,mergeMul_eval,List.map_map,he]
theorem fastSubstitute_eval (x:Fin 6→K) (v:Fin 6→P) (p:P):
    fastEval x (fastSubstitute v p)=evalP x (substitute v p):=by
  have he:fastEval x ∘ fastSubstituteTerm v=evalP x ∘ substituteTerm v:=by
    funext t;exact fastSubstituteTerm_eval x v t
  simp [fastSubstitute,substitute,List.map_map,he]

/-- Sound, exact sorted comparison. Sorting is not an assumption:
the generic merge evaluation theorem holds for arbitrary literal lists. -/
def fastEq (p q:FastPoly):Bool:=(mergeAdd p (Fast.neg q)).isEmpty
theorem fastEq_sound (x:Fin 6→K) {p q:FastPoly} (h:fastEq p q=true):
    fastEval x p=fastEval x q:=by
  have he:mergeAdd p (Fast.neg q)=[]:=by
    unfold fastEq at h
    cases hz:mergeAdd p (Fast.neg q) <;>simp_all
  have hh:fastEval x (mergeAdd p (Fast.neg q))=0:=by rw [he];rfl
  rw [mergeAdd_eval,eval_neg] at hh
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hh)

end M3Graph.R09Loc.Fast
#print axioms M3Graph.R09Loc.Fast.fastSubstitute_eval
#print axioms M3Graph.R09Loc.Fast.fastEq_sound
