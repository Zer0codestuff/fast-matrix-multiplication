import BR09PrimeTracePack
import BR09CaseDataCorePack


/- SOURCE R09FastSparseTrace.lean -/
namespace M3Graph.R09Loc.Fast
open scoped BigOperators Matrix
open M3MixedLaurent
variable {K:Type*} [Field K]

/-- Sparse rows have polynomial entries with the exact positive-integer
prime keys from PrimeKey. No matrix entry is recomputed per trace cell. -/
abbrev SparseRow := List (Fin 55×FastPoly)
def sparseInsert (t:Fin 55×FastPoly):SparseRow→SparseRow
  | []=>[t]
  | u::us=>if t.1=u.1 then (u.1,add t.2 u.2)::us else u::sparseInsert t us
def sparseNorm : SparseRow→SparseRow
  | []=>[]
  | t::ts=>sparseInsert t (sparseNorm ts)
def sparseAdd : SparseRow→SparseRow→SparseRow
  | [],s=>s
  | t::ts,s=>sparseInsert t (sparseAdd ts s)
def sparseNeg (r:SparseRow):SparseRow:=r.map fun t=>(t.1,neg t.2)
def sparseScale (p:FastPoly) (r:SparseRow):SparseRow:=r.map fun t=>(t.1,mul p t.2)
def sparseCut (i:Fin 55) (r:SparseRow):SparseRow:=r.filter fun t=>t.1 ≤ i
def sparseCoeff (j:Fin 55):SparseRow→FastPoly
  | []=>[]
  | t::ts=>if t.1=j then t.2++sparseCoeff j ts else sparseCoeff j ts
def sparseEval (x:Fin 6→K) (j:Fin 55):SparseRow→K
  | []=>0
  | t::ts=>(if t.1=j then fastEval x t.2 else 0)+sparseEval x j ts
def sparseCheck (r s:SparseRow):Bool:=(sparseAdd r (sparseNeg s)).all fun t=>t.2.isEmpty

theorem sparseCoeff_eval (x:Fin 6→K) (j:Fin 55) (r:SparseRow):
    fastEval x (sparseCoeff j r)=sparseEval x j r:=by
  induction r with
  | nil=>rfl
  | cons t ts ih=>by_cases ht:t.1=j <;>simp [sparseCoeff,sparseEval,ht,eval_append,ih]

theorem sparseEval_insert (x:Fin 6→K) (j:Fin 55) (t:Fin 55×FastPoly) (r:SparseRow):
    sparseEval x j (sparseInsert t r)=sparseEval x j [t]+sparseEval x j r:=by
  induction r with
  | nil=>simp [sparseInsert,sparseEval]
  | cons u us ih=>
    by_cases h:t.1=u.1
    · by_cases hj:u.1=j <;>simp [sparseInsert,sparseEval,h,hj] <;>ring
    · simp [sparseInsert,sparseEval,h,ih] <;>ring
theorem sparseEval_norm (x:Fin 6→K) (j:Fin 55) (r:SparseRow):
    sparseEval x j (sparseNorm r)=sparseEval x j r:=by
  induction r with
  | nil=>rfl
  | cons t ts ih=>simp [sparseNorm,sparseEval_insert,sparseEval,ih]
theorem sparseEval_append (x:Fin 6→K) (j:Fin 55) (r s:SparseRow):
    sparseEval x j (r++s)=sparseEval x j r+sparseEval x j s:=by
  induction r with
  | nil=>simp [sparseEval]
  | cons t ts ih=>simp [sparseEval,ih,add_assoc]
theorem sparseEval_add (x:Fin 6→K) (j:Fin 55) (r s:SparseRow):
    sparseEval x j (sparseAdd r s)=sparseEval x j r+sparseEval x j s:=by
  induction r with
  | nil=>simp [sparseAdd,sparseEval]
  | cons t ts ih=>simp [sparseAdd,sparseEval_insert,sparseEval,ih,add_assoc]
theorem sparseEval_neg (x:Fin 6→K) (j:Fin 55) (r:SparseRow):
    sparseEval x j (sparseNeg r)=-sparseEval x j r:=by
  induction r with
  | nil=>simp [sparseNeg,sparseEval]
  | cons t ts ih=>
    change (if t.1=j then fastEval x (neg t.2) else 0)+sparseEval x j (sparseNeg ts)=_
    by_cases ht:t.1=j <;>simp [sparseEval,ht,ih,add_comm]
theorem sparseEval_scale (x:Fin 6→K) (j:Fin 55) (p:FastPoly) (r:SparseRow):
    sparseEval x j (sparseScale p r)=fastEval x p*sparseEval x j r:=by
  induction r with
  | nil=>simp [sparseScale,sparseEval]
  | cons t ts ih=>
    change (if t.1=j then fastEval x (mul p t.2) else 0)+sparseEval x j (sparseScale p ts)=_
    by_cases ht:t.1=j <;>simp [sparseEval,ht,ih,mul_add]
theorem sparseEval_cut (x:Fin 6→K) (i j:Fin 55) (hji:j ≤ i) (r:SparseRow):
    sparseEval x j (sparseCut i r)=sparseEval x j r:=by
  induction r with
  | nil=>rfl
  | cons t ts ih=>
    unfold sparseCut at *
    rw [List.filter_cons]
    by_cases ht:t.1 ≤ i
    · simp [ht,sparseEval,ih]
    · have hne:t.1≠j:=fun h=>ht (h.symm ▸ hji)
      simp [ht,hne,sparseEval,ih]
theorem sparseEval_empty (x:Fin 6→K) (j:Fin 55) (r:SparseRow)
    (h:r.all (fun t=>t.2.isEmpty)=true):sparseEval x j r=0:=by
  induction r with
  | nil=>rfl
  | cons t ts ih=>
    have h':=Bool.and_eq_true_iff.mp h
    have hz:t.2=[]:=by cases he:t.2 <;>simp [he] at h' ⊢
    simp [sparseEval,hz,fastEval,ih h'.2]
theorem sparseCheck_sound (x:Fin 6→K) (j:Fin 55) (r s:SparseRow)
    (h:sparseCheck r s=true):sparseEval x j r=sparseEval x j s:=by
  have he:=sparseEval_empty x j _ h
  rw [sparseEval_add,sparseEval_neg] at he
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using he)

def sparseTableRowCheck (C:CaseData) (R:Fin 55→SparseRow) (i:Fin 55):Bool:=
  (List.finRange 55).all fun j=>check (sparseCoeff j (R i)) (pack (caseMatrix C.spec C.projected i j))
theorem sparseTable_eval (C:CaseData) (R:Fin 55→SparseRow) (h:∀i,sparseTableRowCheck C R i=true)
    (x:Fin 6→K) (i j:Fin 55):sparseEval x j (R i)=evalP x (caseMatrix C.spec C.projected i j):=by
  have hp:=check_sound x (List.all_eq_true.mp (h i) j (by simp))
  rw [sparseCoeff_eval,eval_pack] at hp
  exact hp

def sparseTraceProduct (R:Fin 55→SparseRow) (i:Fin 55):FastTrace 55→SparseRow
  | []=>[]
  | t::ts=>sparseAdd (sparseScale t.2 (sparseCut i (R t.1))) (sparseTraceProduct R i ts)
def sparseCaseRow (C:CaseData) (R:Fin 55→SparseRow) (i:Fin 55):Bool:=
  diagGuardCheck C i && sparseCheck (sparseTraceProduct R i (packTrace (caseTrace C i)))
    [(i,pack (factorProduct (caseDiag C i)))]

theorem sparseTrace_eval (C:CaseData) (R:Fin 55→SparseRow) (h:∀i,sparseTableRowCheck C R i=true)
    (x:Fin 6→K) (i j:Fin 55) (hji:j ≤ i) (T:TraceRow 0 6 55):
    sparseEval x j (sparseTraceProduct R i (packTrace T))=evalP x (traceEntry (caseMatrix C.spec C.projected) j T):=by
  induction T with
  | nil=>rfl
  | cons t ts ih=>
    change sparseEval x j (sparseAdd (sparseScale (pack t.2) (sparseCut i (R t.1)))
      (sparseTraceProduct R i (packTrace ts)))=_
    rw [sparseEval_add,sparseEval_scale,sparseEval_cut x i j hji,eval_pack,sparseTable_eval C R h,ih]
    rw [traceEntry,evalP_plus,evalP_times]

theorem sparseCaseRow_sound (C:CaseData) (R:Fin 55→SparseRow) (ht:∀i,sparseTableRowCheck C R i=true)
    (i j:Fin 55) (hji:j ≤ i) (hc:sparseCaseRow C R i=true) (x:Fin 6→K):
    evalP x (traceEntry (caseMatrix C.spec C.projected) j (caseTrace C i))=evalP x (if i=j then factorProduct (caseDiag C i) else []):=by
  have hh:=sparseCheck_sound x j _ _ (Bool.and_eq_true_iff.mp hc).2
  rw [sparseTrace_eval C R ht x i j hji] at hh
  by_cases hij:i=j <;>simpa [sparseEval,hij,eval_pack,evalP_nil] using hh

-- Literal keys have their positivity from the successor constructor, with
-- no per-entry proof oracle or trusted host data.
def rawKeyTerm (n:Nat) (c:ℤ):FastTerm:=(⟨n+1,Nat.succ_ne_zero n⟩,c)

end M3Graph.R09Loc.Fast
#print axioms M3Graph.R09Loc.Fast.sparseCheck_sound
#print axioms M3Graph.R09Loc.Fast.sparseTable_eval
#print axioms M3Graph.R09Loc.Fast.sparseCaseRow_sound
