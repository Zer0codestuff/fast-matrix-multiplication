import BR09PrimeKeyPack


/- SOURCE R09FastMergeKey.lean -/
namespace M3Graph.R09Loc.Fast
variable {K:Type*} [Field K]

/-- Merge by exact prime key. Evaluation preservation holds even for
unsorted input. Sorted inputs make equal-key cancellation linear. -/
def mergeAddFuel : Nat→FastPoly→FastPoly→FastPoly
  | 0,p,q=>p++q
  | _+1,[],q=>q
  | _+1,p,[]=>p
  | n+1,a::as,b::bs=>
    if a.1.val=b.1.val then
      if a.2+b.2=0 then mergeAddFuel n as bs else (a.1,a.2+b.2)::mergeAddFuel n as bs
    else if a.1.val < b.1.val then a::mergeAddFuel n as (b::bs)
    else b::mergeAddFuel n (a::as) bs

def mergeAdd (p q:FastPoly):FastPoly:=mergeAddFuel (p.length+q.length) p q

/-- Even exhausting fuel simply concatenates, so evaluation correctness
is unconditional. The actual length budget is chosen for full merging. -/
theorem mergeAddFuel_eval (x:Fin 6→K) (n:Nat) (p q:FastPoly):
    fastEval x (mergeAddFuel n p q)=fastEval x p+fastEval x q:=by
  induction n generalizing p q with
  | zero=>exact eval_append x p q
  | succ n ih=>
    cases p with
    | nil=>simp [mergeAddFuel,fastEval]
    | cons a as=>
      cases q with
      | nil=>simp [mergeAddFuel,fastEval]
      | cons b bs=>
        by_cases he:a.1.val=b.1.val
        · have hk:a.1=b.1:=Subtype.ext he
          by_cases hc:a.2+b.2=0
          · simp only [mergeAddFuel,if_pos he,if_true,if_pos hc,ih,fastEval,termEval,hk]
            have hc':(a.2:K)+(b.2:K)=0:=by simpa using congrArg (fun z:ℤ=>(z:K)) hc
            linear_combination -(keyEval x b.1)*hc'
          · simp only [mergeAddFuel,if_pos he,if_true,if_neg hc,fastEval,ih,termEval,Int.cast_add,hk]
            ring
        · by_cases hl:a.1.val < b.1.val
          · simp only [mergeAddFuel,if_neg he,if_pos hl,fastEval,ih]
            ring
          · simp only [mergeAddFuel,if_neg he,if_neg hl,fastEval,ih]
            ring

theorem mergeAdd_eval (x:Fin 6→K) (p q:FastPoly):fastEval x (mergeAdd p q)=fastEval x p+fastEval x q:=
  mergeAddFuel_eval x _ p q

def sortPoly : FastPoly→FastPoly
  | []=>[]
  | t::ts=>mergeAdd (if t.2=0 then [] else [t]) (sortPoly ts)
theorem sortPoly_eval (x:Fin 6→K) (p:FastPoly):fastEval x (sortPoly p)=fastEval x p:=by
  induction p with
  | nil=>rfl
  | cons t ts ih=>
    rw [sortPoly,mergeAdd_eval,ih]
    by_cases h:t.2=0 <;>simp [h,fastEval,termEval]

def mergeMul : FastPoly→FastPoly→FastPoly
  | [],_=>[]
  | t::ts,q=>mergeAdd (q.map (mulTerm t)) (mergeMul ts q)
theorem mergeMul_eval (x:Fin 6→K) (p q:FastPoly):fastEval x (mergeMul p q)=fastEval x p*fastEval x q:=by
  induction p with
  | nil=>simp [mergeMul,fastEval]
  | cons t ts ih=>simp [mergeMul,mergeAdd_eval,eval_mulTerm_map,ih,fastEval,add_mul]

end M3Graph.R09Loc.Fast
#print axioms M3Graph.R09Loc.Fast.mergeAdd_eval
#print axioms M3Graph.R09Loc.Fast.mergeMul_eval
