import BR09FastSourceCheckPack


/- SOURCE R09CompactTable.lean -/
namespace M3Graph.R09Loc.Fast
open M3MixedLaurent
variable {K:Type*} [Field K]

/-- A direct reference row with syntactically normalized polynomial
entries. The full row comparison checks every zero, every coefficient
and every cell, without searching a sparse row 55 times. -/
def compactReference (C:CaseData) (i:Fin 55):SparseRow:=
  ((List.finRange 55).map fun j=>(j,fastCaseMatrix C.spec C.projected i j)).filter
    (fun t=> !t.2.isEmpty)
def compactTableCheck (C:CaseData) (R:Fin 55→SparseRow) (i:Fin 55):Bool:=
  decide (R i=compactReference C i)

theorem sparseEval_filter_nonempty (x:Fin 6→K) (j:Fin 55) (r:SparseRow):
    sparseEval x j (r.filter fun t=> !t.2.isEmpty)=sparseEval x j r:=by
  induction r with
  | nil=>rfl
  | cons t ts ih=>
    cases h:t.2 with
    | nil=>simp [List.filter_cons,h,sparseEval,fastEval,ih]
    | cons a as=>simp [List.filter_cons,h,sparseEval,ih]

theorem sparseEval_indexed (x:Fin 6→K) (j:Fin 55) (f:Fin 55→FastPoly)
    (L:List (Fin 55)) (h:L.Nodup):
    sparseEval x j (L.map fun i=>(i,f i))=if j∈L then fastEval x (f j) else 0:=by
  induction L with
  | nil=>simp [sparseEval]
  | cons i L ih=>
    have h' := List.nodup_cons.mp h
    by_cases hij:i=j
    · subst i
      simp [sparseEval,h'.1,ih h'.2]
    · have hji:j≠i:=Ne.symm hij
      simp [sparseEval,hij,hji,ih h'.2]

theorem compactReference_eval (C:CaseData) (x:Fin 6→K) (i j:Fin 55):
    sparseEval x j (compactReference C i)=evalP x (caseMatrix C.spec C.projected i j):=by
  unfold compactReference
  rw [sparseEval_filter_nonempty,sparseEval_indexed x j _ _ (List.nodup_finRange _)]
  rw [if_pos (List.mem_finRange j),fastCaseMatrix_eval]

theorem compactTable_eval (C:CaseData) (R:Fin 55→SparseRow) (h:∀i,compactTableCheck C R i=true)
    (x:Fin 6→K) (i j:Fin 55):sparseEval x j (R i)=evalP x (caseMatrix C.spec C.projected i j):=by
  have he:R i=compactReference C i:=of_decide_eq_true (h i)
  rw [he,compactReference_eval]
end M3Graph.R09Loc.Fast
#print axioms M3Graph.R09Loc.Fast.compactTable_eval
