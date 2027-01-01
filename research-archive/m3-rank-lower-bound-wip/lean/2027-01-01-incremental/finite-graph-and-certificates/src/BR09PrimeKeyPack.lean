import BR09PolyCorePack
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime


/- SOURCE R09PrimeKey.lean -/
namespace M3Graph.R09Loc.Fast
open scoped BigOperators
open M3MixedLaurent
variable {K:Type*} [CommRing K]

/-- A monomial key is a positive integer. Its multiplication is exact
natural-number multiplication: no bounded-degree, radix carry, hash
collision, native oracle, or modular probabilistic premise is involved.
Distinct primes encode the six independent variables. -/
def keyPrime : Fin 6→Nat:=![2,3,5,7,11,13]
theorem keyPrime_prime (i:Fin 6):(keyPrime i).Prime:=by
  fin_cases i <;>norm_num [keyPrime]
theorem keyPrime_inj:Function.Injective keyPrime:=by decide
abbrev Key := {n:Nat // n≠0}
def keyOf (e:Fin 6→Nat):Key:=⟨∏i:Fin 6,keyPrime i^e i,
  Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (keyPrime_prime i).ne_zero)⟩
def keyMul (a b:Key):Key:=⟨a.val*b.val,mul_ne_zero a.property b.property⟩
def keyEval (x:Fin 6→K) (a:Key):K:=∏i:Fin 6,x i^(a.val.factorization (keyPrime i))

theorem keyOf_factorization (e:Fin 6→Nat) (i:Fin 6):(keyOf e).val.factorization (keyPrime i)=e i:=by
  change (∏j:Fin 6,keyPrime j^e j).factorization (keyPrime i)=e i
  rw [Nat.factorization_prod_apply (fun j _=>pow_ne_zero _ (keyPrime_prime j).ne_zero)]
  simp_rw [Nat.Prime.factorization_pow (keyPrime_prime _),Finsupp.single_apply,keyPrime_inj.eq_iff]
  simp [Finset.sum_ite_eq']

theorem keyEval_of (x:Fin 6→K) (e:Fin 6→Nat):keyEval x (keyOf e)=∏i:Fin 6,x i^e i:=by
  simp [keyEval,keyOf_factorization]

theorem keyEval_mul (x:Fin 6→K) (a b:Key):keyEval x (keyMul a b)=keyEval x a*keyEval x b:=by
  unfold keyEval
  change (∏i:Fin 6,x i^((a.val*b.val).factorization (keyPrime i)))=_
  rw [Nat.factorization_mul a.property b.property]
  simp_rw [Finsupp.add_apply,pow_add,Finset.prod_mul_distrib]

abbrev FastTerm:=Key×ℤ
abbrev FastPoly:=List FastTerm
def termEval (x:Fin 6→K) (t:FastTerm):K:=(t.2:K)*keyEval x t.1
def fastEval (x:Fin 6→K):FastPoly→K
  | []=>0
  | t::ts=>termEval x t+fastEval x ts

def insert (t:FastTerm):FastPoly→FastPoly
  | []=>if t.2=0 then [] else [t]
  | u::us=>if t.2=0 then u::us
    else if t.1.val=u.1.val then
      if t.2+u.2=0 then us else (u.1,t.2+u.2)::us
    else u::insert t us

def norm : FastPoly→FastPoly
  | []=>[]
  | t::ts=>insert t (norm ts)
def add (a b:FastPoly):FastPoly:=norm (a++b)
def neg (a:FastPoly):FastPoly:=a.map fun t=>(t.1,-t.2)
def mulTerm (a b:FastTerm):FastTerm:=(keyMul a.1 b.1,a.2*b.2)
def mul (a b:FastPoly):FastPoly:=norm (a.flatMap fun t=>b.map (mulTerm t))
def check (a b:FastPoly):Bool:=(add a (neg b)).isEmpty

def packTerm (t:Term 0 6):FastTerm:=(keyOf t.1.2,t.2)
def pack (p:P):FastPoly:=p.map packTerm

@[simp] theorem eval_insert (x:Fin 6→K) (t:FastTerm) (p:FastPoly):fastEval x (insert t p)=termEval x t+fastEval x p:=by
  induction p with
  | nil=>by_cases ht:t.2=0 <;>simp [insert,fastEval,termEval,ht]
  | cons u us ih=>
    by_cases ht:t.2=0
    · simp [insert,fastEval,termEval,ht]
    by_cases hk:t.1.val=u.1.val
    · have hkey:t.1=u.1:=Subtype.ext hk
      by_cases hc:t.2+u.2=0
      · have hc':(t.2:K)+(u.2:K)=0:=by simpa using congrArg (fun z:ℤ=>(z:K)) hc
        simp [insert,fastEval,termEval,ht,hk,hkey,hc]
        linear_combination -(keyEval x u.1)*hc'
      · simp [insert,fastEval,termEval,ht,hk,hkey,hc,Int.cast_add,add_mul,add_assoc]
    · simp [insert,fastEval,ht,hk,ih] <;>ring

@[simp] theorem eval_norm (x:Fin 6→K) (p:FastPoly):fastEval x (norm p)=fastEval x p:=by
  induction p with
  | nil=>rfl
  | cons t ts ih=>simp [norm,fastEval,ih]
theorem eval_append (x:Fin 6→K) (p q:FastPoly):fastEval x (p++q)=fastEval x p+fastEval x q:=by
  induction p with
  | nil=>simp [fastEval]
  | cons t ts ih=>simp [fastEval,ih,add_assoc]
@[simp] theorem eval_add (x:Fin 6→K) (p q:FastPoly):fastEval x (add p q)=fastEval x p+fastEval x q:=by
  rw [add,eval_norm,eval_append]
@[simp] theorem eval_neg (x:Fin 6→K) (p:FastPoly):fastEval x (neg p)=-fastEval x p:=by
  induction p with
  | nil=>simp [neg,fastEval]
  | cons t ts ih=>
    change termEval x (t.1,-t.2)+fastEval x (neg ts)=-(termEval x t+fastEval x ts)
    rw [ih]
    simp [termEval,Int.cast_neg] <;>ring
@[simp] theorem eval_mulTerm (x:Fin 6→K) (a b:FastTerm):termEval x (mulTerm a b)=termEval x a*termEval x b:=by
  simp [mulTerm,termEval,Int.cast_mul,keyEval_mul] <;>ring
theorem eval_mulTerm_map (x:Fin 6→K) (a:FastTerm) (b:FastPoly):fastEval x (b.map (mulTerm a))=termEval x a*fastEval x b:=by
  induction b with
  | nil=>simp [fastEval]
  | cons t ts ih=>simp [fastEval,ih,mul_add]
@[simp] theorem eval_mul (x:Fin 6→K) (p q:FastPoly):fastEval x (mul p q)=fastEval x p*fastEval x q:=by
  rw [mul,eval_norm]
  induction p with
  | nil=>simp [fastEval]
  | cons t ts ih=>simp [List.flatMap_cons,eval_append,eval_mulTerm_map,fastEval,ih,add_mul]
theorem check_sound (x:Fin 6→K) {p q:FastPoly} (h:check p q=true):fastEval x p=fastEval x q:=by
  unfold check at h
  have he:add p (neg q)=[]:=by
    cases hz:add p (neg q) <;>simp_all
  have hh:fastEval x (add p (neg q))=0:=by rw [he];rfl
  rw [eval_add,eval_neg] at hh
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hh)

end M3Graph.R09Loc.Fast
namespace M3Graph.R09Loc.Fast
open scoped BigOperators
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem termEval_pack (x:Fin 6→K) (t:Term 0 6):termEval x (packTerm t)=evalTerm (nilBase (K:=K)) x t:=by
  simp [termEval,packTerm,keyEval_of,evalTerm,evalMon]
@[simp] theorem eval_pack (x:Fin 6→K) (p:P):fastEval x (pack p)=evalP x p:=by
  induction p with
  | nil=>rfl
  | cons t ts ih=>
    change termEval x (packTerm t)+fastEval x (pack ts)=evalTerm (nilBase (K:=K)) x t+evalP x ts
    rw [termEval_pack,ih]
end M3Graph.R09Loc.Fast
#print axioms M3Graph.R09Loc.Fast.keyOf_factorization
#print axioms M3Graph.R09Loc.Fast.eval_mul
#print axioms M3Graph.R09Loc.Fast.eval_pack
#print axioms M3Graph.R09Loc.Fast.check_sound
