import BR09FastSparseCorePack
import BR09MergeKeyPack


/- SOURCE R09FastMergeRows.lean -/
namespace M3Graph.R09Loc.Fast
variable {K:Type*} [Field K]

def mergeRowsFuel : Nat→SparseRow→SparseRow→SparseRow
  | 0,r,s=>r++s
  | _+1,[],s=>s
  | _+1,r,[]=>r
  | n+1,a::as,b::bs=>
    if a.1=b.1 then (a.1,mergeAdd a.2 b.2)::mergeRowsFuel n as bs
    else if a.1 < b.1 then a::mergeRowsFuel n as (b::bs)
    else b::mergeRowsFuel n (a::as) bs

def mergeRows (r s:SparseRow):SparseRow:=mergeRowsFuel (r.length+s.length) r s

theorem mergeRowsFuel_eval (x:Fin 6→K) (j:Fin 55) (n:Nat) (r s:SparseRow):
    sparseEval x j (mergeRowsFuel n r s)=sparseEval x j r+sparseEval x j s:=by
  induction n generalizing r s with
  | zero=>exact sparseEval_append x j r s
  | succ n ih=>
    cases r with
    | nil=>simp [mergeRowsFuel,sparseEval]
    | cons a as=>
      cases s with
      | nil=>simp [mergeRowsFuel,sparseEval]
      | cons b bs=>
        by_cases he:a.1=b.1
        · by_cases hj:b.1=j <;>simp [mergeRowsFuel,sparseEval,he,hj,mergeAdd_eval,ih] <;>ring
        · by_cases hl:a.1 < b.1
          · simp only [mergeRowsFuel,if_neg he,if_pos hl,sparseEval,ih]
            ring
          · simp only [mergeRowsFuel,if_neg he,if_neg hl,sparseEval,ih]
            ring

theorem mergeRows_eval (x:Fin 6→K) (j:Fin 55) (r s:SparseRow):
    sparseEval x j (mergeRows r s)=sparseEval x j r+sparseEval x j s:=
  mergeRowsFuel_eval x j _ r s

def mergeScale (p:FastPoly) (r:SparseRow):SparseRow:=r.map fun t=>(t.1,mergeMul p t.2)
theorem mergeScale_eval (x:Fin 6→K) (j:Fin 55) (p:FastPoly) (r:SparseRow):
    sparseEval x j (mergeScale p r)=fastEval x p*sparseEval x j r:=by
  induction r with
  | nil=>simp [mergeScale,sparseEval]
  | cons t ts ih=>
    change (if t.1=j then fastEval x (mergeMul p t.2) else 0)+sparseEval x j (mergeScale p ts)=_
    by_cases ht:t.1=j <;>simp [sparseEval,ht,mergeMul_eval,ih,mul_add]

def mergeRowCheck (r s:SparseRow):Bool:=(mergeRows r (sparseNeg s)).all fun t=>t.2.isEmpty
theorem mergeRowCheck_sound (x:Fin 6→K) (j:Fin 55) (r s:SparseRow)
    (h:mergeRowCheck r s=true):sparseEval x j r=sparseEval x j s:=by
  have he:=sparseEval_empty x j _ h
  rw [mergeRows_eval,sparseEval_neg] at he
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using he)

end M3Graph.R09Loc.Fast
#print axioms M3Graph.R09Loc.Fast.mergeRows_eval
#print axioms M3Graph.R09Loc.Fast.mergeRowCheck_sound
