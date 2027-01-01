import Mathlib.Tactic.LinearCombination
import SymbolicPivotDet
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi


/- SOURCE MixedLaurentCertificate.lean -/
/-! Sparse mixed Laurent/polynomial syntax: the first block requires nonzero field coordinates; the second admits zero shear values.
The executable syntax is finite signed-exponent arithmetic over ℤ.
Every boolean check has a field evaluation theorem, including positive
characteristic; coefficients are cast, never divided by integers. -/
namespace M3MixedLaurent
open scoped BigOperators
abbrev Exp (m l:Nat):=(Fin m→ℤ)×(Fin l→ℕ)
abbrev Term (m l:Nat):=Exp m l×ℤ
abbrev Poly (m l:Nat):=List (Term m l)

def insertTerm {m l:Nat} (t:Term m l):Poly m l→Poly m l
  | []=>if t.2=0 then [] else [t]
  | u::us=>if t.2=0 then u::us else if t.1=u.1 then
      if t.2+u.2=0 then us else (u.1,t.2+u.2)::us
    else u::insertTerm t us

def normalize {m l:Nat}:Poly m l→Poly m l
  | []=>[]
  | t::ts=>insertTerm t (normalize ts)

def plus {m l:Nat} (p q:Poly m l):Poly m l:=normalize (p++q)
def neg {m l:Nat} (p:Poly m l):Poly m l:=p.map fun t=>(t.1,-t.2)
def minus {m l:Nat} (p q:Poly m l):Poly m l:=plus p (neg q)
def timesTerm {m l:Nat} (p q:Term m l):Term m l:=((fun i=>p.1.1 i+q.1.1 i,fun i=>p.1.2 i+q.1.2 i),p.2*q.2)
def times {m l:Nat} (p q:Poly m l):Poly m l:=normalize (p.flatMap fun t=>q.map (timesTerm t))

def one (m l:Nat):Poly m l:=[((fun _=>0,fun _=>0),1)]
def monomial (e:Exp m l) (c:ℤ):Poly m l:=if c=0 then [] else [(e,c)]

variable {K:Type*} [Field K]
variable {m l:Nat}

def evalMon (x:Fin m→K) (y:Fin l→K) (e:Exp m l):K:=(∏ i:Fin m,x i ^ (e.1 i))*(∏ j:Fin l,y j ^ (e.2 j))
def evalTerm (x:Fin m→K) (y:Fin l→K) (t:Term m l):K:=(t.2:K)*evalMon x y t.1
def eval (x:Fin m→K) (y:Fin l→K):Poly m l→K
  | []=>0
  | t::ts=>evalTerm x y t+eval x y ts

@[simp] theorem eval_insertTerm (x:Fin m→K) (y:Fin l→K) (t:Term m l) (p:Poly m l):
    eval x y (insertTerm t p)=evalTerm x y t+eval x y p:=by
  induction p with
  | nil=>by_cases ht:t.2=0 <;> simp [insertTerm,eval,evalTerm,ht]
  | cons u us ih=>
    by_cases ht:t.2=0
    · simp [insertTerm,eval,evalTerm,ht]
    by_cases he:t.1=u.1
    · by_cases hc:t.2+u.2=0
      · have hc':(t.2:K)+(u.2:K)=0:=by simpa using congrArg (fun z:ℤ=>(z:K)) hc
        simp [insertTerm,eval,evalTerm,ht,he,hc]
        linear_combination -(evalMon x y u.1)*hc'
      · simp [insertTerm,eval,evalTerm,ht,he,hc,Int.cast_add,add_mul,add_assoc]
    · simp [insertTerm,eval,ht,he,ih]
      ring

@[simp] theorem eval_normalize (x:Fin m→K) (y:Fin l→K) (p:Poly m l):eval x y (normalize p)=eval x y p:=by
  induction p with
  | nil=>rfl
  | cons t ts ih=>simp [normalize,eval,ih]

theorem eval_append (x:Fin m→K) (y:Fin l→K) (p q:Poly m l):eval x y (p++q)=eval x y p+eval x y q:=by
  induction p with
  | nil=>simp [eval]
  | cons t ts ih=>simp [eval,ih,add_assoc]

@[simp] theorem eval_plus (x:Fin m→K) (y:Fin l→K) (p q:Poly m l):eval x y (plus p q)=eval x y p+eval x y q:=by
  rw [plus,eval_normalize,eval_append]

@[simp] theorem eval_neg (x:Fin m→K) (y:Fin l→K) (p:Poly m l):eval x y (neg p)=-eval x y p:=by
  induction p with
  | nil=>simp [neg,eval]
  | cons t ts ih=>
    change evalTerm x y (t.1,-t.2)+eval x y (neg ts)=-(evalTerm x y t+eval x y ts)
    rw [ih]
    simp only [evalTerm,Int.cast_neg,neg_mul]
    ring

@[simp] theorem eval_minus (x:Fin m→K) (y:Fin l→K) (p q:Poly m l):eval x y (minus p q)=eval x y p-eval x y q:=by
  simp [minus,sub_eq_add_neg]

theorem eval_timesTerm (x:Fin m→K) (y:Fin l→K) (hx:∀i,x i≠0) (p q:Term m l):
    evalTerm x y (timesTerm p q)=evalTerm x y p*evalTerm x y q:=by
  change ((p.2*q.2:ℤ):K)*((∏i:Fin m,x i^(p.1.1 i+q.1.1 i))*(∏j:Fin l,y j^(p.1.2 j+q.1.2 j)))=
    ((p.2:K)*((∏i:Fin m,x i^p.1.1 i)*(∏j:Fin l,y j^p.1.2 j)))*
    ((q.2:K)*((∏i:Fin m,x i^q.1.1 i)*(∏j:Fin l,y j^q.1.2 j)))
  simp_rw [zpow_add₀ (hx _),pow_add,Finset.prod_mul_distrib,Int.cast_mul]
  ring

theorem eval_timesTerm_map (x:Fin m→K) (y:Fin l→K) (hx:∀i,x i≠0) (t:Term m l) (q:Poly m l):
    eval x y (q.map (timesTerm t))=evalTerm x y t*eval x y q:=by
  induction q with
  | nil=>simp [eval]
  | cons u us ih=>simp [eval,eval_timesTerm x y hx,ih,mul_add]

@[simp] theorem eval_times (x:Fin m→K) (y:Fin l→K) (hx:∀i,x i≠0) (p q:Poly m l):
    eval x y (times p q)=eval x y p*eval x y q:=by
  rw [times,eval_normalize]
  induction p with
  | nil=>simp [eval]
  | cons t ts ih=>
    rw [List.flatMap_cons,eval_append,eval_timesTerm_map x y hx,ih]
    simp [eval,add_mul]

@[simp] theorem eval_one (x:Fin m→K) (y:Fin l→K):eval x y (one m l)=1:=by simp [one,eval,evalTerm,evalMon]

def eqCheck {m l:Nat} (p q:Poly m l):Bool:=(minus p q).isEmpty
theorem eqCheck_correct (x:Fin m→K) (y:Fin l→K) {p q:Poly m l} (h:eqCheck p q=true):eval x y p=eval x y q:=by
  have he:minus p q=[]:=by
    unfold eqCheck at h
    cases he:minus p q <;>simp [he] at h ⊢
  have hh:=congrArg (eval x y) he
  rw [eval_minus] at hh
  exact sub_eq_zero.mp hh

/-- All-entry checker for an explicitly supplied symbolic Schur step.
The pivot inverse is separately certified by a polynomial identity;
intermediate matrices need not be recomputed recursively by the kernel. -/
abbrev LMat (m l n:Nat):=Fin n→Fin n→Poly m l
def evalMat (x:Fin m→K) (y:Fin l→K) {n:Nat} (A:LMat m l n):Matrix (Fin n) (Fin n) K:=fun i j=>eval x y (A i j)

def schurEntry {m l n:Nat} (A:LMat m l (n+1)) (iv:Poly m l) (i j:Fin n):Poly m l:=
  minus (A i.succ j.succ) (times (times (A i.succ 0) iv) (A 0 j.succ))

def stepCheck {m l n:Nat} (A:LMat m l (n+1)) (iv:Poly m l) (N:LMat m l n):Bool:=
  eqCheck (times (A 0 0) iv) (one m l) &&
    ((List.finRange n).all fun i=>(List.finRange n).all fun j=>eqCheck (schurEntry A iv i j) (N i j))

theorem stepCheck_correct (x:Fin m→K) (y:Fin l→K) (hx:∀i,x i≠0)
    {n:Nat} {A:LMat m l (n+1)} {iv:Poly m l} {N:LMat m l n} (h:stepCheck A iv N=true):
    evalMat x y A 0 0≠0 ∧ evalMat x y N=M3Graph.pivotSchur (evalMat x y A):=by
  have h0 := eqCheck_correct x y (Bool.and_eq_true_iff.mp h).1
  rw [eval_times x y hx,eval_one] at h0
  have ha:eval x y (A 0 0)≠0:=by intro hz;rw [hz,zero_mul] at h0;exact zero_ne_one h0
  have hi:eval x y iv=(eval x y (A 0 0))⁻¹:=by
    rw [←one_div]
    apply (eq_div_iff ha).mpr
    simpa [mul_comm] using h0
  refine ⟨ha,?_⟩
  ext i j
  have hz:=List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (by simp)) j (by simp)
  have he:=eqCheck_correct x y hz
  change eval x y (N i j)=eval x y (A i.succ j.succ)-eval x y (A i.succ 0)/eval x y (A 0 0)*eval x y (A 0 j.succ)
  simpa [schurEntry,eval_times x y hx,hi,div_eq_mul_inv] using he.symm

inductive PivotCertificate (m l:Nat):(n:Nat)→LMat m l n→Prop
  | nil (A:LMat m l 0):PivotCertificate m l 0 A
  | step {n:Nat} (A:LMat m l (n+1)) (iv:Poly m l) (N:LMat m l n)
      (h:stepCheck A iv N=true) (tail:PivotCertificate m l n N):PivotCertificate m l (n+1) A

theorem pivotCertificate_sound (x:Fin m→K) (y:Fin l→K) (hx:∀i,x i≠0) {n:Nat} {A:LMat m l n}
    (h:PivotCertificate m l n A):M3Graph.pivotAll n (evalMat x y A):=by
  induction h with
  | nil => trivial
  | step A iv N hs tail ih =>
    obtain ⟨hp,he⟩:=stepCheck_correct x y hx hs
    change evalMat x y A 0 0≠0∧M3Graph.pivotAll _ (M3Graph.pivotSchur (evalMat x y A))
    exact ⟨hp,he ▸ ih⟩

end M3MixedLaurent
#print axioms M3MixedLaurent.eqCheck_correct
#print axioms M3MixedLaurent.stepCheck_correct
#print axioms M3MixedLaurent.pivotCertificate_sound

/- SOURCE R09OrdinaryPoly.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
open scoped BigOperators
abbrev P:=Poly 0 6
def nilBase {K:Type*}:Fin 0→K:=Fin.elim0
def evalP {K:Type*} [Field K] (x:Fin 6→K) (p:P):K:=eval nilBase x p
def constantP (c:ℤ):P:=if c=0 then [] else [((Fin.elim0,fun _=>0),c)]
def varP (i:Fin 6):P:=[((Fin.elim0,fun j=>if i=j then 1 else 0),1)]
def powerP (p:P):Nat→P
  | 0=>one 0 6
  | n+1=>times p (powerP p n)
def sumP :List P→P
  | []=>[]
  | p::ps=>plus p (sumP ps)
def productP :List P→P
  | []=>one 0 6
  | p::ps=>times p (productP ps)

/-- Packed polynomial in six ordinary variables; low seven bits encode the
signed coefficient, then six unsigned base-eight exponent digits. -/
def ordinaryTerm (k:Nat):Term 0 6:=
  ((Fin.elim0,fun i=>k/128/8^i.val%8),
    if k%2=0 then ((k%128/2:Nat):ℤ) else -((k%128/2:Nat):ℤ))
def ordinaryPoly (ks:List Nat):P:=ks.map ordinaryTerm

variable {K:Type*} [Field K]
theorem emptyBase_nonzero (i:Fin 0):nilBase (K:=K) i≠0:=Fin.elim0 i
@[simp] theorem evalP_plus (x:Fin 6→K) (p q:P):evalP x (plus p q)=evalP x p+evalP x q:=eval_plus _ _ _ _
@[simp] theorem evalP_neg (x:Fin 6→K) (p:P):evalP x (neg p)=-evalP x p:=eval_neg _ _ _
@[simp] theorem evalP_minus (x:Fin 6→K) (p q:P):evalP x (minus p q)=evalP x p-evalP x q:=eval_minus _ _ _ _
@[simp] theorem evalP_times (x:Fin 6→K) (p q:P):evalP x (times p q)=evalP x p*evalP x q:=eval_times _ _ emptyBase_nonzero _ _
@[simp] theorem evalP_one (x:Fin 6→K):evalP x (one 0 6)=1:=eval_one _ _
@[simp] theorem evalP_nil (x:Fin 6→K):evalP x []=0:=rfl
@[simp] theorem evalP_constant (x:Fin 6→K) (c:ℤ):evalP x (constantP c)=(c:K):=by
  by_cases hc:c=0 <;>simp [constantP,hc,evalP,eval,evalTerm,evalMon]
@[simp] theorem evalP_var (x:Fin 6→K) (i:Fin 6):evalP x (varP i)=x i:=by
  simp [varP,evalP,eval,evalTerm,evalMon,Finset.prod_eq_single i,Ne.symm]

@[simp] theorem evalP_power (x:Fin 6→K) (p:P) (m:Nat):evalP x (powerP p m)=evalP x p^m:=by
  induction m with
  | zero=>simp [powerP]
  | succ m ih=>simp [powerP,ih,pow_succ']
@[simp] theorem evalP_sum (x:Fin 6→K) (p:List P):evalP x (sumP p)=(p.map (evalP x)).sum:=by
  induction p with
  | nil=>rfl
  | cons t ts ih=>simp [sumP,ih]
@[simp] theorem evalP_product (x:Fin 6→K) (p:List P):evalP x (productP p)=(p.map (evalP x)).prod:=by
  induction p with
  | nil=>simp [productP]
  | cons t ts ih=>simp [productP,ih]

def factorPoly (i:Fin 12):P:=
  if hi:i.val<6 then varP ⟨i.val,hi⟩
  else if i.val<9 then plus (varP ⟨i.val-6,by omega⟩) (one 0 6)
  else minus (varP ⟨i.val-6,by omega⟩) (one 0 6)
def factorProduct (L:List (Fin 12×Nat)):P:=
  productP (L.map fun t=>powerP (factorPoly t.1) t.2)

theorem factorProduct_nonzero (x:Fin 6→K) (L:List (Fin 12×Nat))
    (h:∀t∈L,evalP x (factorPoly t.1)≠0):evalP x (factorProduct L)≠0:=by
  induction L with
  | nil=>simp [factorProduct,productP]
  | cons t ts ih=>
    simp only [factorProduct,List.map_cons,productP,evalP_times,evalP_power]
    exact mul_ne_zero (pow_ne_zero _ (h t (by simp))) (ih (fun u hu=>h u (by simp [hu])))

def substituteTerm (v:Fin 6→P) (t:Term 0 6):P:=
  times (constantP t.2) (productP ((List.finRange 6).map fun i=>powerP (v i) (t.1.2 i)))
def substitute (v:Fin 6→P) (p:P):P:=sumP (p.map (substituteTerm v))
theorem substitute_eval (x:Fin 6→K) (v:Fin 6→P) (p:P):
    evalP x (substitute v p)=evalP (fun i=>evalP x (v i)) p:=by
  induction p with
  | nil=>rfl
  | cons t ts ih=>
    simp only [substitute,List.map_cons,sumP,evalP_plus,substituteTerm,evalP_times,
      evalP_constant,evalP_product,List.map_map,Function.comp_apply,evalP_power]
    rw [show (sumP (ts.map (substituteTerm v)))=substitute v ts from rfl,ih]
    simp [evalP,eval,evalTerm,evalMon,←Fin.prod_univ_def]
    left
    apply Finset.prod_congr rfl
    intro i hi
    exact evalP_power x (v i) (t.1.2 i)
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.factorProduct_nonzero
#print axioms M3Graph.R09Loc.substitute_eval

/- SOURCE R09TensorDefs.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
open scoped BigOperators
variable {K:Type*} [Field K]
abbrev PTensor:=Fin 6→Fin 6→Fin 6→P
def rotatedTensor (f:PTensor) (t:Fin 3):PTensor:=
  if t=0 then f else if t=1 then (fun a b c=>f c a b) else fun a b c=>f b c a
abbrev Tensor3 (K:Type*) := Fin 6→Fin 6→Fin 6→K

def evalTensor (x:Fin 6→K) (f:PTensor):Tensor3 K:=fun a b c=>evalP x (f a b c)
def RankNine (f:Tensor3 K):Prop:=
  ∃U V W:Fin 9→Fin 6→K,∀a b c,f a b c=∑i,U i a*V i b*W i c

end M3Graph.R09Loc

/- SOURCE R09CanonicalData.lean -/
namespace M3Graph.R09Loc
set_option maxRecDepth 100000
def canonicalData : Array P := #[ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [],
ordinaryPoly [8195,2],
ordinaryPoly [8194,3],
ordinaryPoly [],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [],
ordinaryPoly [1027,2],
ordinaryPoly [1026,3],
ordinaryPoly [],
ordinaryPoly [9219,1026,8194,3],
ordinaryPoly [9218,1027,8195,2],
ordinaryPoly [],
ordinaryPoly [1026,3],
ordinaryPoly [1027,2],
ordinaryPoly [65539],
ordinaryPoly [1027,2],
ordinaryPoly [1026,3],
ordinaryPoly [65538],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [1026,3],
ordinaryPoly [1027,2],
ordinaryPoly [],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [],
ordinaryPoly [8194,3],
ordinaryPoly [8195,2],
ordinaryPoly [],
ordinaryPoly [3],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [],
ordinaryPoly [8195,2],
ordinaryPoly [8194,3],
ordinaryPoly [],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [4194307],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [2],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [3],
ordinaryPoly [],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [],
ordinaryPoly [8194,3],
ordinaryPoly [8195,2],
ordinaryPoly [],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [],
ordinaryPoly [131,2],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [8323,130,8194,3],
ordinaryPoly [8195,2],
ordinaryPoly [8194,3],
ordinaryPoly [130,3],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [131,2],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [130,3],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [1155,130,1026,3],
ordinaryPoly [1027,2],
ordinaryPoly [1026,3],
ordinaryPoly [9347,1154,8322,131,9218,1027,8195,2],
ordinaryPoly [9219,1026,8194,3],
ordinaryPoly [9218,8195,1027,2],
ordinaryPoly [1154,131,1027,2],
ordinaryPoly [1026,3],
ordinaryPoly [1027,2],
ordinaryPoly [1155,130,1026,3],
ordinaryPoly [1027,2],
ordinaryPoly [1026,3],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [1154,1027,131,2],
ordinaryPoly [1026,3],
ordinaryPoly [1027,2],
ordinaryPoly [130,3],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [8322,131,8195,2],
ordinaryPoly [8194,3],
ordinaryPoly [8195,2],
ordinaryPoly [131,2],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [130,3],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [524291],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [131,2],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [131,2],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [8323,130,8194,3],
ordinaryPoly [8195,2],
ordinaryPoly [8194,3],
ordinaryPoly [130,3],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [131,2],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [524290],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [130,3],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [4194306],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [3],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [2],
ordinaryPoly [],
ordinaryPoly [130,3],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [8322,131,8195,2],
ordinaryPoly [8194,3],
ordinaryPoly [2,8195],
ordinaryPoly [131,2],
ordinaryPoly [3],
ordinaryPoly [2],
ordinaryPoly [130,3],
ordinaryPoly [2],
ordinaryPoly [3],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [],
ordinaryPoly [131,2],
ordinaryPoly [3],
ordinaryPoly []]
def canonicalBase:PTensor:=fun a b c=>canonicalData[36*a.val+6*b.val+c.val]?.getD []
end M3Graph.R09Loc

/- SOURCE R09CanonFamilyDefs.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
open scoped BigOperators
variable {K:Type*} [Field K]
def CanonRankNine (p q r u v w:K):Prop:=RankNine (evalTensor ![p,q,r,u,v,w] canonicalBase)

/-- Physical-family interface. The terminal predicates retain this witness;
merely preserving a rank-nine decomposition would not preserve the old
literal-label thin-plane constraints used at the terminal. -/
structure CanonFamily (K:Type*) [Field K] where
  Hold:K→K→K→K→K→K→Prop
  rankNine:∀(p q r u v w:K),Hold p q r u v w→CanonRankNine p q r u v w
  cyclic:∀(p q r u v w:K),Hold p q r u v w→Hold q r p w u v
  dihedral : ∀ (p q r u v w : K), (p ≠ 0) → (q ≠ 0) → (r ≠ 0) → Hold p q r u v w → Hold r q p (1-q-u) (1-r-w) (1-p-v)

end M3Graph.R09Loc

/- SOURCE R09PackedData.lean -/
/-! Compact, exact encoding of the six-variable sparse Laurent charts.
Three signed exponent digits (offset eight), three natural exponent
digits, coefficient sign and magnitude in the low five bits. Decoding is
pure natural/integer arithmetic; all resulting polynomial equalities
are checked by the proof kernel, not by trust in this encoder. -/
namespace M3Graph.R09
open M3MixedLaurent
def digit (k i:Nat):Nat:=(k/32/16^i)%16
def unpackTerm (k:Nat):Term 3 3:=
  ((fun i=>(digit k i.val:ℤ)-8,fun j=>digit k (j.val+3)),
   if k%2=0 then ((k%32/2:ℕ):ℤ) else -((k%32/2:ℕ):ℤ))
def unpackPoly (L:List Nat):Poly 3 3:=L.map unpackTerm
def unpackMat (n:Nat) (D:Array (Array (List Nat))):LMat 3 3 n:=
  fun i j=>unpackPoly ((D[i.val]?.getD #[])[j.val]?.getD [])
end M3Graph.R09
namespace M3Graph.R09
open M3MixedLaurent
def rowBlockCheck {n:Nat} (A:LMat 3 3 (n+1)) (iv:Poly 3 3) (N:LMat 3 3 n) (L:List (Fin n)):Bool:=
  L.all fun i=>(List.finRange n).all fun j=>eqCheck (schurEntry A iv i j) (N i j)

theorem stepCheck_from_blocks {n:Nat} (A:LMat 3 3 (n+1)) (iv:Poly 3 3) (N:LMat 3 3 n)
    (blocks:List (List (Fin n)))
    (h0:eqCheck (times (A 0 0) iv) (one 3 3)=true)
    (hc:blocks.flatten=List.finRange n)
    (hs:∀L∈blocks,rowBlockCheck A iv N L=true):stepCheck A iv N=true:=by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨h0,List.all_eq_true.mpr ?_⟩
  intro i hi
  rw [←hc] at hi
  obtain ⟨L,hL,hLi⟩:=List.mem_flatten.mp hi
  exact List.all_eq_true.mp (hs L hL) i hLi

end M3Graph.R09
#print axioms M3Graph.R09.stepCheck_from_blocks

/- SOURCE R09MixedSubstitution.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
open scoped BigOperators
abbrev MP:=Poly 3 3
abbrev MTensor:=Fin 6→Fin 6→Fin 6→MP
def mixedConstant (c:ℤ):MP:=if c=0 then [] else [((fun _=>0,fun _=>0),c)]
def mixedBaseVar (i:Fin 3) (e:ℤ:=1):MP:=[((fun j=>if i=j then e else 0,fun _=>0),1)]
def mixedShearVar (i:Fin 3):MP:=[((fun _=>0,fun j=>if i=j then 1 else 0),1)]
def mixedPower (p:MP):Nat→MP
  | 0=>one 3 3
  | n+1=>times p (mixedPower p n)
def mixedSum :List MP→MP
  | []=>[]
  | p::ps=>plus p (mixedSum ps)
def mixedProd :List MP→MP
  | []=>one 3 3
  | p::ps=>times p (mixedProd ps)
def mixedSubTerm (v:Fin 6→MP) (t:Term 0 6):MP:=
  times (mixedConstant t.2) (mixedProd ((List.finRange 6).map fun i=>mixedPower (v i) (t.1.2 i)))
def mixedSubstitute (v:Fin 6→MP) (p:P):MP:=mixedSum (p.map (mixedSubTerm v))

variable {K:Type*} [Field K]
theorem eval_mixedConstant (x y:Fin 3→K) (c:ℤ):eval x y (mixedConstant c)=(c:K):=by
  by_cases hc:c=0 <;>simp [mixedConstant,hc,eval,evalTerm,evalMon]
theorem eval_mixedBaseVar (x y:Fin 3→K) (i:Fin 3) (e:ℤ):eval x y (mixedBaseVar i e)=x i^e:=by
  simp [mixedBaseVar,eval,evalTerm,evalMon,Finset.prod_eq_single i,Ne.symm]
theorem eval_mixedShearVar (x y:Fin 3→K) (i:Fin 3):eval x y (mixedShearVar i)=y i:=by
  simp [mixedShearVar,eval,evalTerm,evalMon,Finset.prod_eq_single i,Ne.symm]
theorem eval_mixedPower (x y:Fin 3→K) (hx:∀i,x i≠0) (p:MP) (n:Nat):
    eval x y (mixedPower p n)=eval x y p^n:=by
  induction n with
  | zero=>simp [mixedPower]
  | succ n ih=>simp [mixedPower,eval_times x y hx,ih,pow_succ']
theorem eval_mixedSum (x y:Fin 3→K) (p:List MP):eval x y (mixedSum p)=(p.map (eval x y)).sum:=by
  induction p with
  | nil=>rfl
  | cons p ps ih=>simp [mixedSum,ih]
theorem eval_mixedProd (x y:Fin 3→K) (hx:∀i,x i≠0) (p:List MP):
    eval x y (mixedProd p)=(p.map (eval x y)).prod:=by
  induction p with
  | nil=>simp [mixedProd]
  | cons p ps ih=>simp [mixedProd,eval_times x y hx,ih]

theorem mixedSubstitute_eval (x y:Fin 3→K) (hx:∀i,x i≠0) (v:Fin 6→MP) (p:P):
    eval x y (mixedSubstitute v p)=evalP (fun i=>eval x y (v i)) p:=by
  induction p with
  | nil=>rfl
  | cons t ts ih=>
    simp only [mixedSubstitute,List.map_cons,mixedSum,eval_plus,mixedSubTerm,eval_times x y hx,
      eval_mixedConstant,eval_mixedProd x y hx,List.map_map,Function.comp_apply,eval_mixedPower x y hx]
    rw [show mixedSum (ts.map (mixedSubTerm v))=mixedSubstitute v ts from rfl,ih]
    simp [evalP,eval,evalTerm,evalMon,←Fin.prod_univ_def]
    left
    apply Finset.prod_congr rfl
    intro i hi
    exact eval_mixedPower x y hx (v i) (t.1.2 i)

def oldGaugeVar (i:Fin 6):MP:=
  (![mixedBaseVar 0,mixedBaseVar 1,mixedBaseVar 2 (-1),
      plus (minus (one 3 3) (mixedBaseVar 1)) (times (times (mixedBaseVar 1) (mixedBaseVar 2)) (mixedShearVar 1)),
      neg (times (mixedBaseVar 1) (mixedShearVar 0)),
      minus (minus (one 3 3) (mixedBaseVar 2 (-1)))
        (times (times (mixedBaseVar 1) (mixedBaseVar 2 (-1))) (mixedShearVar 2))]:Fin 6→MP) i

def canonicalAtOld (a b c:Fin 6):MP:=mixedSubstitute oldGaugeVar (canonicalBase a b c)

def mixedEvalTensor (x y:Fin 3→K) (T:MTensor):Tensor3 K:=fun a b c=>eval x y (T a b c)

theorem canonicalAtOld_eval (x y:Fin 3→K) (hx:∀i,x i≠0):
    mixedEvalTensor x y canonicalAtOld=
      evalTensor (fun i=>eval x y (oldGaugeVar i)) canonicalBase:=by
  funext a b c
  exact mixedSubstitute_eval x y hx _ _

theorem gaugeVar_inverse (p q r u v w:K) (hp:p≠0) (hq:q≠0) (hr:r≠0):
    (fun i=>eval (![p,q,r⁻¹]:Fin 3→K) (![ -v/q,r*(u-1+q)/q,(1-r-w)/(q*r)]:Fin 3→K) (oldGaugeVar i))=
      (![p,q,r,u,v,w]:Fin 6→K):=by
  funext i
  have hn:∀j:Fin 3,(![p,q,r⁻¹]:Fin 3→K) j≠0:=by intro j;fin_cases j <;>simp [hp,hq,hr]
  fin_cases i <;>
    simp [oldGaugeVar,eval_plus,eval_minus,eval_one,eval_neg,eval_times _ _ hn,
      eval_mixedBaseVar,eval_mixedShearVar,inv_inv] <;> field_simp [hq,hr] <;> ring
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedSubstitute_eval
#print axioms M3Graph.R09Loc.gaugeVar_inverse

/- SOURCE R09LinearTensorMaps.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def firstMap (L:Matrix (Fin 6) (Fin 6) K) (f:Tensor3 K):Tensor3 K:=
  fun a b c=>∑ j,L a j*f j b c
def secondMap (L:Matrix (Fin 6) (Fin 6) K) (f:Tensor3 K):Tensor3 K:=
  fun a b c=>∑ j,L b j*f a j c
def thirdMap (L:Matrix (Fin 6) (Fin 6) K) (f:Tensor3 K):Tensor3 K:=
  fun a b c=>∑ j,L c j*f a b j

theorem rankNine_firstMap (L:Matrix (Fin 6) (Fin 6) K) (f:Tensor3 K) (h:RankNine f):
    RankNine (firstMap L f):=by
  obtain ⟨U,V,W,h⟩:=h
  refine ⟨fun i a=>∑ j,L a j*U i j,V,W,?_⟩
  intro a b c
  simp only [firstMap,h,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem rankNine_secondMap (L:Matrix (Fin 6) (Fin 6) K) (f:Tensor3 K) (h:RankNine f):
    RankNine (secondMap L f):=by
  obtain ⟨U,V,W,h⟩:=h
  refine ⟨U,fun i b=>∑ j,L b j*V i j,W,?_⟩
  intro a b c
  simp only [secondMap,h,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem rankNine_thirdMap (L:Matrix (Fin 6) (Fin 6) K) (f:Tensor3 K) (h:RankNine f):
    RankNine (thirdMap L f):=by
  obtain ⟨U,V,W,h⟩:=h
  refine ⟨U,V,fun i c=>∑ j,L c j*W i j,?_⟩
  intro a b c
  simp only [thirdMap,h,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

def mixedFirstMap (L:LMat 3 3 6) (f:MTensor):MTensor:=
  fun a b c=>mixedSum ((List.finRange 6).map fun j=>times (L a j) (f j b c))
def mixedSecondMap (L:LMat 3 3 6) (f:MTensor):MTensor:=
  fun a b c=>mixedSum ((List.finRange 6).map fun j=>times (L b j) (f a j c))
def mixedThirdMap (L:LMat 3 3 6) (f:MTensor):MTensor:=
  fun a b c=>mixedSum ((List.finRange 6).map fun j=>times (L c j) (f a b j))

theorem mixedFirstMap_eval (x y:Fin 3→K) (hx:∀i,x i≠0) (L:LMat 3 3 6) (f:MTensor):
    mixedEvalTensor x y (mixedFirstMap L f)=firstMap (evalMat x y L) (mixedEvalTensor x y f):=by
  funext a b c
  simp [mixedEvalTensor,mixedFirstMap,firstMap,evalMat,eval_mixedSum,eval_times x y hx,Fin.sum_univ_def,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  exact eval_times x y hx _ _
theorem mixedSecondMap_eval (x y:Fin 3→K) (hx:∀i,x i≠0) (L:LMat 3 3 6) (f:MTensor):
    mixedEvalTensor x y (mixedSecondMap L f)=secondMap (evalMat x y L) (mixedEvalTensor x y f):=by
  funext a b c
  simp [mixedEvalTensor,mixedSecondMap,secondMap,evalMat,eval_mixedSum,eval_times x y hx,Fin.sum_univ_def,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  exact eval_times x y hx _ _
theorem mixedThirdMap_eval (x y:Fin 3→K) (hx:∀i,x i≠0) (L:LMat 3 3 6) (f:MTensor):
    mixedEvalTensor x y (mixedThirdMap L f)=thirdMap (evalMat x y L) (mixedEvalTensor x y f):=by
  funext a b c
  simp [mixedEvalTensor,mixedThirdMap,thirdMap,evalMat,eval_mixedSum,eval_times x y hx,Fin.sum_univ_def,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  exact eval_times x y hx _ _
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.rankNine_firstMap
#print axioms M3Graph.R09Loc.rankNine_secondMap
#print axioms M3Graph.R09Loc.rankNine_thirdMap

/- SOURCE R09DihedralData.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent M3Graph.R09
def cycleVars:Fin 6→P:=![varP 1,varP 2,varP 0,varP 5,varP 3,varP 4]
def cyclicCheck (a b c:Fin 6):Bool:=eqCheck (rotatedTensor canonicalBase 1 a b c) (substitute cycleVars (canonicalBase a b c))
def idMixedVars:Fin 6→MP:=![mixedBaseVar 0,mixedBaseVar 1,mixedBaseVar 2,mixedShearVar 0,mixedShearVar 1,mixedShearVar 2]
def dihedMixedVars:Fin 6→MP:=![mixedBaseVar 2,mixedBaseVar 1,mixedBaseVar 0,minus (minus (one 3 3) (mixedBaseVar 1)) (mixedShearVar 0),minus (minus (one 3 3) (mixedBaseVar 2)) (mixedShearVar 2),minus (minus (one 3 3) (mixedBaseVar 0)) (mixedShearVar 1)]
def dihedMap0:LMat 3 3 6:=unpackMat 6 #[#[[],[],[],[],[69890],[]],#[[],[69890],[],[],[],[]],#[[],[69891],[69891,69378],[],[],[69378]],#[[],[],[],[69890],[],[]],#[[69890],[],[],[],[],[]],#[[],[69890],[77570,69890,69379],[],[],[77570,69379]]]
def dihedMap1:LMat 3 3 6:=unpackMat 6 #[#[[],[],[],[],[69890],[]],#[[],[69890],[],[],[],[]],#[[],[69891],[69891,69858],[],[],[69858]],#[[],[],[],[69890],[],[]],#[[69890],[],[],[],[],[]],#[[],[69890],[70370,69890,69859],[],[],[70370,69859]]]
def dihedMap2:LMat 3 3 6:=unpackMat 6 #[#[[],[],[],[],[69890],[]],#[[],[69890],[],[],[],[]],#[[],[69891],[69891,61698],[],[],[61698]],#[[],[],[],[69890],[],[]],#[[69890],[],[],[],[],[]],#[[],[69890],[61730,69890,61699],[],[],[61730,61699]]]
def dihedData0:Array (List Nat):=#[[69891],[69890],[],[78083,69890],[78082,69891],[],[69890],[69891],[],[78082,69891],[78083,69890],[],[],[],[],[],[33624323],[],[69923,69890],[69891],[69890],[78115,69922,78082,69891],[78083,69890],[78082,69891],[69922,69891],[69890],[69891],[78114,69923,78083,69890],[78082,69891],[78083,69890],[],[],[],[],[33624322],[],[69890],[69891],[],[69891],[69890],[],[69891],[],[],[69890],[69891],[],[],[],[],[],[69890],[],[69922,69891],[69890],[69891],[69923,69890],[69891],[69890],[69923,69890],[69891],[69890],[69922,69891],[69890],[69891],[],[],[],[],[69891],[],[],[],[],[69890],[69891],[],[],[],[],[69891],[69890],[],[],[],[],[],[69891],[],[],[],[],[69922,69891],[69890],[69891],[2167043],[69890],[69891],[69923,69890],[69891],[69890],[],[],[],[],[69890],[],[70403,69890],[70402,69891],[],[78595,70402,78082,69891],[78594,70403,78083,69890],[],[69891],[69890],[],[78083,69890],[78082,69891],[],[69890],[69891],[],[78082,69891],[78083,69890],[],[70435,69922,70402,69891],[70403,69890],[70402,69891],[78627,70434,78114,69923,78594,70403,78083,69890],[78595,70402,78082,69891],[78594,78083,70403,69890],[69923,69890],[69891],[69890],[78115,69922,78082,69891],[78083,69890],[78082,69891],[69922,69891],[69890],[69891],[78114,69923,78083,69890],[78082,69891],[69890,78083],[70402,69891],[70403,69890],[200963],[70403,69890],[70402,69891],[200962],[69890],[69891],[69890],[69891],[69890],[69891],[69891],[69890],[69891],[69890],[69891],[69890],[70434,69923,70403,69890],[70402,69891],[70403,69890],[70435,69922,70402,69891],[70403,69890],[70402,69891],[69922,69891],[69890],[69891],[69923,69890],[69891],[69890],[69923,69890],[69891],[69890],[69922,69891],[69890],[69891],[],[],[],[70402,69891],[70403,69890],[],[],[],[],[69890],[69891],[],[],[],[],[69891],[69890],[],[],[],[],[70434,70403,69923,69890],[70402,69891],[70403,69890],[2167042],[69891],[69890],[69922,69891],[69890],[69891],[],[],[],[69923,69890],[69891],[]]
def dihedStage0:MTensor:=fun a b c=>unpackPoly (dihedData0[36*a.val+6*b.val+c.val]?.getD [])
def dihedData1:Array (List Nat):=#[[70402,69891],[70403,69890],[200963],[70403,69890],[70402,69891],[200962],[69890],[69891],[69890],[69891],[69890],[69891],[69891],[69890],[69891],[69890],[69891],[69890],[70434,69923,70403,69890],[70402,69891],[70403,69890],[70435,69922,70402,69891],[70403,69890],[70402,69891],[69922,69891],[69890],[69891],[69923,69890],[69891],[69890],[69923,69890],[69891],[69890],[69922,69891],[69890],[69891],[69890],[69891],[],[69891],[69890],[],[69891],[],[],[69890],[69891],[],[],[],[],[],[69890],[],[69922,69891],[69890],[69891],[69923,69890],[69891],[69890],[69923,69890],[69891],[69890],[69922,69891],[69890],[69891],[],[],[],[],[69891],[],[69891],[69890],[],[69890],[69891],[],[69890],[],[],[],[],[],[],[],[],[69379],[],[],[69923,69890],[69891],[69890],[69922,69891],[69890],[69891],[69922,69891,2167042],[],[],[],[],[],[],[],[],[69411,69378],[],[],[70403,69890],[70402,69891],[],[78595,70402,78082,69891],[78594,70403,78083,69890],[],[69891],[69890],[],[78083,69890],[78082,69891],[],[69890],[69891],[],[78082,69891],[78083,69890],[],[70435,69922,70402,69891],[70403,69890],[70402,69891],[78627,70434,78114,69923,78594,70403,78083,69890],[78595,70402,78082,69891],[78594,78083,70403,69890],[69923,69890],[69891],[69890],[78115,69922,78082,69891],[78083,69890],[78082,69891],[69922,69891],[69890],[69891],[78114,69923,78083,69890],[78082,69891],[69890,78083],[69891],[69890],[],[78083,69890],[78082,69891],[],[69890],[69891],[],[78082,69891],[78083,69890],[],[],[],[],[],[33624323],[],[69923,69890],[69891],[69890],[78115,69922,78082,69891],[78083,69890],[78082,69891],[69922,69891],[69890],[69891],[78114,69923,78083,69890],[78082,69891],[78083,69890],[],[],[],[],[33624322],[],[69890],[69891],[],[78082,69891],[78083,69890],[],[69891],[],[],[],[],[],[],[],[],[77571,69378],[],[],[69922,69891],[69890],[69891],[78114,78083,69923,69890],[78082,69891],[78083,69890],[69923,69890,2167043],[],[],[],[],[],[],[],[],[77603,77570,69410,69379],[],[]]
def dihedStage1:MTensor:=fun a b c=>unpackPoly (dihedData1[36*a.val+6*b.val+c.val]?.getD [])
def dihedData2:Array (List Nat):=#[[69922,69891],[69890],[69891],[69923,69890],[69891],[69890],[69890],[69891],[69890],[69891],[69890],[69891],[69891],[],[],[69890],[],[],[70434,69923,70403,69890],[70402,69891],[70403,69890],[70435,69922,70402,69891],[70403,69890],[70402,69891],[70402,69891],[70403,69890],[200963],[70403,69890],[70402,69891],[200962],[70403,69890],[],[],[70402,69891],[],[],[69923,69890],[69891],[69890],[69922,69891],[69890],[69891],[69891],[],[],[69890],[69891],[],[69890],[],[],[69891],[],[],[69922,69891],[69890],[69891],[69923,69890],[69891],[69890],[69890],[69891],[],[69891],[69890],[],[69891],[],[],[69890],[],[],[69922,69891,2167042],[],[],[],[],[],[69890],[],[],[],[],[],[69891],[],[],[],[],[],[69923,69890],[69891],[69890],[69922,69891],[69890],[69891],[69891],[69890],[],[69890],[69891],[],[69890],[],[],[69891],[],[],[69923,69890],[69891],[69890],[78115,69922,78082,69891],[78083,69890],[78082,69891],[69891],[69890],[],[78083,69890],[78082,69891],[],[69890],[],[69859],[78082,69891],[],[69858,78051],[70435,69922,70402,69891],[70403,69890],[70402,69891],[78627,70434,78114,69923,78594,70403,78083,69890],[78595,70402,78082,69891],[78594,78083,70403,69890],[70403,69890],[70402,69891],[],[78595,70402,78082,69891],[78594,70403,78083,69890],[],[70402,69891],[],[70371,69858],[78594,70403,78083,69890],[],[70370,78563,69859,78050],[69922,69891],[69890],[69891],[78114,69923,78083,69890],[78082,69891],[78083,69890],[69890],[69891],[],[78082,69891],[78083,69890],[],[69891],[69890],[],[78083,69890],[78082,69891,33624322],[],[69923,69890],[69891],[69890],[78115,69922,78082,69891],[78083,69890],[78082,69891],[69891],[69890],[],[78083,69890],[78082,69891],[],[69890],[69891],[],[78082,69891],[78083,69890,33624323],[],[69923,69890,2167043],[],[],[],[],[],[69891],[],[],[],[],[],[69890],[],[],[],[],[],[69922,69891],[69890],[69891],[78114,78083,69923,69890],[78082,69891],[78083,69890],[69890],[69891],[],[78082,69891],[78083,69890],[],[69891],[],[],[78083,69890],[],[]]
def dihedStage2:MTensor:=fun a b c=>unpackPoly (dihedData2[36*a.val+6*b.val+c.val]?.getD [])
def dihedData3:Array (List Nat):=#[[69891],[69890],[],[69923,69890],[69922,69891],[],[69890],[69891],[],[69891],[69890],[],[],[],[],[69890],[69891],[],[70403,69890],[70402,69891],[],[70435,69922,70402,69891],[70434,69923,70403,69890],[],[70402,69891],[70403,69890],[70402,69891,200962],[70403,69890],[70402,69891],[70403,69890,200963],[],[],[],[70402,69891],[70403,69890],[],[69890],[69891],[],[69922,69891],[69923,69890],[],[69891],[],[],[69890],[69891],[],[],[],[],[69891],[69890],[],[69891],[69890],[],[69923,69890],[69922,69891],[],[69890],[69891],[69890],[69891],[69890],[69891],[],[],[],[69890],[69891],[],[],[],[],[],[69922,69891,2167042],[],[],[],[],[],[69890],[],[],[],[],[],[69891],[],[69890],[69891],[],[69922,69891],[69923,69890],[],[69891],[69890],[69891],[69890],[69891],[69890],[],[],[],[69891],[69890],[],[78083,69890],[69891],[69890],[78115,69922,78082,69891],[69923,69890],[69922,69891],[78082,69891],[69890],[69891],[78083,69890],[69891],[69890],[],[],[],[78082,69891],[69890],[69891],[78595,70402,78082,69891],[70403,69890],[70402,69891],[78627,70434,78114,69923,78594,70403,78083,69890],[70435,69922,70402,69891],[70434,69923,70403,69890],[78594,70403,78083,69890],[70402,69891],[70403,69890],[78595,70402,78082,69891],[70403,69890],[70402,69891],[],[],[],[78594,70403,78083,69890],[70402,69891],[70403,69890],[78082,69891],[69890],[69891],[78114,69923,78083,69890],[69922,69891],[69923,69890],[78083,69890],[69891],[69890],[78082,69891],[69890],[69891],[78082,69891,33624322],[69890],[69891],[78083,69890],[69891],[69890],[78083,69890],[69891],[69890],[78115,69922,78082,69891],[69923,69890],[69922,69891],[78082,69891],[69890],[69891],[78083,69890],[69891],[69890],[78083,69890,33624323],[69891],[69890],[78082,69891],[69890],[69891],[],[],[],[],[69923,69890,2167043],[],[],[],[],[],[69891],[],[],[],[],[],[69890],[],[78082,69891],[69890],[69891],[78114,78083,69923,69890],[69922,69891],[69923,69890],[78083,69890],[69891],[69890],[78082,69891],[69890],[69891],[],[],[],[78083,69890],[69891],[]]
def dihedStage3:MTensor:=fun a b c=>unpackPoly (dihedData3[36*a.val+6*b.val+c.val]?.getD [])
def dihedCheck0 (a b c:Fin 6):Bool:=eqCheck (dihedStage0 a b c) (mixedSubstitute idMixedVars (canonicalBase b a c))
def dihedCheck1 (a b c:Fin 6):Bool:=eqCheck (dihedStage1 a b c) (mixedFirstMap dihedMap0 dihedStage0 a b c)
def dihedCheck2 (a b c:Fin 6):Bool:=eqCheck (dihedStage2 a b c) (mixedSecondMap dihedMap1 dihedStage1 a b c)
def dihedCheck3 (a b c:Fin 6):Bool:=eqCheck (dihedStage3 a b c) (mixedThirdMap dihedMap2 dihedStage2 a b c)
def dihedCheck4 (a b c:Fin 6):Bool:=eqCheck (dihedStage3 a b c) (mixedSubstitute dihedMixedVars (canonicalBase a b c))
end M3Graph.R09Loc
