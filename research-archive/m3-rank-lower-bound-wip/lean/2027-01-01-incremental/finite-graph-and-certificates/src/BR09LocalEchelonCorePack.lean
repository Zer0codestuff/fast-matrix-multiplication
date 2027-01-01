import BR09MergeRowsPack
import BR09CaseCorePack


/- SOURCE R09LocalEchelonCore.lean -/
namespace M3Graph.R09Loc.Fast
open M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

/-- Every checked row is a guarded linear combination of its original row
and *earlier* certified rows, rather than a fully expanded left multiplier.
This DAG eliminates the huge repeated symbolic coefficients of the latter. -/
structure LocalEchelonRow where
  row : SparseRow
  weights : List (Fin 55 × FastPoly)
  divisor : List (Fin 12 × Nat)
  pivots : List (Fin 12 × Nat)
  negative : Bool

def emptyLocalRow : LocalEchelonRow := ⟨[],[],[],[],false⟩
def localAt (D:Array LocalEchelonRow) (i:Fin 55):LocalEchelonRow:=
  D[i.val]?.getD emptyLocalRow
def guardedPoly (L:List (Fin 12×Nat)):FastPoly:=sortPoly (pack (factorProduct L))
def signedGuardedPoly (negative:Bool) (L:List (Fin 12×Nat)):FastPoly:=
  if negative then neg (guardedPoly L) else guardedPoly L

def evalRow (x:Fin 6→K) (r:SparseRow):Fin 55→K:=fun j=>sparseEval x j r
def localSource (R:Fin 55→SparseRow) (D:Array LocalEchelonRow) (i j:Fin 55):SparseRow:=
  if j=i then R i else (localAt D j).row
def localProduct (A:Fin 55→SparseRow):List (Fin 55×FastPoly)→SparseRow
  | []=>[]
  | t::ts=>mergeRows (mergeScale t.2 (A t.1)) (localProduct A ts)

def localCheck (C:CaseData) (R:Fin 55→SparseRow) (D:Array LocalEchelonRow) (i:Fin 55):Bool:=
  let d:=localAt D i
  (d.weights.all fun t=>t.1 ≤ i) &&
  ((d.divisor++d.pivots).all fun t=>C.spec.units.contains t.1) &&
  mergeRowCheck (localProduct (localSource R D i) d.weights) (mergeScale (guardedPoly d.divisor) d.row) &&
  mergeRowCheck (sparseCut i d.row) [(i,signedGuardedPoly d.negative d.pivots)]

@[simp] theorem eval_guardedPoly (x:Fin 6→K) (L:List (Fin 12×Nat)):
    fastEval x (guardedPoly L)=evalP x (factorProduct L):=by
  simp [guardedPoly,sortPoly_eval,eval_pack]
theorem guardedPoly_ne_zero (C:CaseData) (x:Fin 6→K) (L:List (Fin 12×Nat))
    (hguard:∀i∈C.spec.units,evalP x (factorPoly i)≠0)
    (h: (L.all fun t=>C.spec.units.contains t.1)=true):
    fastEval x (guardedPoly L)≠0:=by
  rw [eval_guardedPoly]
  apply factorProduct_nonzero
  intro t ht
  exact hguard t.1 (List.contains_iff_mem.mp (List.all_eq_true.mp h t ht))

theorem signedGuardedPoly_ne_zero (C:CaseData) (x:Fin 6→K) (n:Bool) (L:List (Fin 12×Nat))
    (hguard:∀i∈C.spec.units,evalP x (factorPoly i)≠0)
    (h:(L.all fun t=>C.spec.units.contains t.1)=true):
    fastEval x (signedGuardedPoly n L)≠0:=by
  have he:=guardedPoly_ne_zero C x L hguard h
  rw [eval_guardedPoly] at he
  cases n <;>simp [signedGuardedPoly,eval_neg,he]

theorem evalRow_merge (x:Fin 6→K) (r s:SparseRow):
    evalRow x (mergeRows r s)=evalRow x r+evalRow x s:=by
  funext j
  exact mergeRows_eval x j r s

theorem evalRow_scale (x:Fin 6→K) (p:FastPoly) (r:SparseRow):
    evalRow x (mergeScale p r)=fastEval x p • evalRow x r:=by
  funext j
  exact mergeScale_eval x j p r

theorem eval_localProduct_mem (x:Fin 6→K) (S:Submodule K (Fin 55→K))
    (A:Fin 55→SparseRow) (tr:List (Fin 55×FastPoly))
    (h:∀t∈tr,evalRow x (A t.1)∈S):
    evalRow x (localProduct A tr)∈S:=by
  induction tr with
  | nil=>exact S.zero_mem
  | cons t ts ih=>
    rw [localProduct,evalRow_merge,evalRow_scale]
    exact S.add_mem (S.smul_mem _ (h t (by simp))) (ih (fun u hu=>h u (by simp [hu])))

theorem localCheck_parts (C:CaseData) (R:Fin 55→SparseRow) (D:Array LocalEchelonRow) (i:Fin 55)
    (h:localCheck C R D i=true):
    (∀t∈(localAt D i).weights,t.1 ≤ i) ∧
    ((localAt D i).divisor.all fun t=>C.spec.units.contains t.1)=true ∧
    ((localAt D i).pivots.all fun t=>C.spec.units.contains t.1)=true ∧
    mergeRowCheck (localProduct (localSource R D i) (localAt D i).weights)
      (mergeScale (guardedPoly (localAt D i).divisor) (localAt D i).row)=true ∧
    mergeRowCheck (sparseCut i (localAt D i).row)
      [(i,signedGuardedPoly (localAt D i).negative (localAt D i).pivots)]=true:=by
  simpa [localCheck,Bool.and_eq_true,List.all_append,List.all_eq_true,and_assoc] using h

theorem local_row_mem (C:CaseData) (R:Fin 55→SparseRow) (D:Array LocalEchelonRow)
    (x:Fin 6→K) (S:Submodule K (Fin 55→K)) (i:Fin 55)
    (hguard:∀i∈C.spec.units,evalP x (factorPoly i)≠0)
    (h:localCheck C R D i=true)
    (hR:evalRow x (R i)∈S)
    (hD:∀ j < i,evalRow x (localAt D j).row∈S):
    evalRow x (localAt D i).row∈S:=by
  obtain ⟨hw,hd,hp,he,htri⟩:=localCheck_parts C R D i h
  have hm:=eval_localProduct_mem x S (localSource R D i) (localAt D i).weights (by
    intro t ht
    have hle:=hw t ht
    by_cases hti:t.1=i
    · simpa [localSource,hti] using hR
    · simpa [localSource,hti] using hD t.1 (lt_of_le_of_ne hle hti))
  have he' : evalRow x (localProduct (localSource R D i) (localAt D i).weights)=
      evalRow x (mergeScale (guardedPoly (localAt D i).divisor) (localAt D i).row):=by
    funext j
    exact mergeRowCheck_sound x j _ _ he
  rw [he',evalRow_scale] at hm
  have hn:=guardedPoly_ne_zero C x (localAt D i).divisor hguard hd
  have hh:=S.smul_mem (fastEval x (guardedPoly (localAt D i).divisor))⁻¹ hm
  rw [smul_smul,inv_mul_cancel₀ hn,one_smul] at hh
  exact hh

theorem local_lower_eval (C:CaseData) (R:Fin 55→SparseRow) (D:Array LocalEchelonRow)
    (x:Fin 6→K) (i j:Fin 55) (hji:j ≤ i) (h:localCheck C R D i=true):
    sparseEval x j (localAt D i).row=
      if i=j then fastEval x (signedGuardedPoly (localAt D i).negative (localAt D i).pivots) else 0:=by
  have he:=mergeRowCheck_sound x j _ _ (localCheck_parts C R D i h).2.2.2.2
  rw [sparseEval_cut x i j hji] at he
  simpa [sparseEval] using he

end M3Graph.R09Loc.Fast
#print axioms M3Graph.R09Loc.Fast.local_row_mem
#print axioms M3Graph.R09Loc.Fast.local_lower_eval
