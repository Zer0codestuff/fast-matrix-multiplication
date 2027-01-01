import BR09OldDAGHybridSpecPack
import BR09FastSparseCorePack


/- SOURCE R09OldPrepackCore.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open M3Graph.R09Loc.Fast
open scoped BigOperators
variable {K:Type*} [Field K]

/-- Optional exact prepacked speed path. The data are never trusted:
every matrix cell and weight is compared in the kernel with the
original Laurent source using the previously proved monomial shift. -/
abbrev OldPMat := Fin 60→Fin 60→FastPoly
abbrev OldPTrace := List (Fin 60×FastPoly)
def prepackCell (A:LMat 3 3 60) (P:OldPMat) (i j:Fin 60):Bool:=
  shiftBound 8 (A i j) && fastEq (P i j) (shiftPoly 8 (A i j))
def prepackRow (A:LMat 3 3 60) (P:OldPMat) (i:Fin 60):Bool:=
  (List.finRange 60).all (prepackCell A P i)
theorem prepackCell_sound (A:LMat 3 3 60) (P:OldPMat) (i j:Fin 60)
    (h:prepackCell A P i j=true) (x y:Fin 3→K) (hx:∀k,x k≠0):
    fastEval (Fin.append x y) (P i j)=shiftScale x 8*eval x y (A i j):=by
  have hh:=Bool.and_eq_true_iff.mp h
  exact (fastEq_sound (Fin.append x y) hh.2).trans (shiftPoly_eval x y hx _ _ hh.1)

def prepackTrace (T:TraceRow 3 3 60) (P:OldPTrace):Bool:=
  (T.all fun t=>shiftBound 8 t.2) && decide (P=T.map fun t=>(t.1,shiftPoly 8 t.2))
def prepackTraceEntry (P:OldPMat) (j:Fin 60):OldPTrace→FastPoly
  | []=>[]
  | t::ts=>mergeAdd (mergeMul t.2 (P t.1 j)) (prepackTraceEntry P j ts)
theorem prepackTraceEntry_eval (A:LMat 3 3 60) (P:OldPMat) (j:Fin 60) (T:TraceRow 3 3 60)
    (x y:Fin 3→K) (hx:∀k,x k≠0)
    (hT:(T.all fun t=>shiftBound 8 t.2)=true)
    (hP:∀t∈T,fastEval (Fin.append x y) (P t.1 j)=shiftScale x 8*eval x y (A t.1 j)):
    fastEval (Fin.append x y) (prepackTraceEntry P j (T.map fun t=>(t.1,shiftPoly 8 t.2)))=
      (shiftScale x 8)^2*eval x y (traceEntry A j T):=by
  induction T with
  | nil=>simp [prepackTraceEntry,traceEntry,fastEval,eval]
  | cons t ts ih=>
    have hhead:=List.all_eq_true.mp hT t (by simp)
    have htail: (ts.all fun t=>shiftBound 8 t.2)=true:=List.all_eq_true.mpr (fun u hu=>List.all_eq_true.mp hT u (by simp [hu]))
    simp only [List.map_cons,prepackTraceEntry,mergeAdd_eval,mergeMul_eval,traceEntry,eval_plus,eval_times x y hx]
    rw [shiftPoly_eval x y hx _ _ hhead,hP t (by simp),ih htail (fun u hu=>hP u (by simp [hu]))]
    ring

def prepackMon8:FastPoly:=[(keyOf (Fin.append (fun _:Fin 3=>8) (fun _:Fin 3=>0)),1)]
theorem prepackMon8_eval (x y:Fin 3→K):
    fastEval (Fin.append x y) prepackMon8=shiftScale x 8:=by
  unfold prepackMon8 shiftScale
  simp only [fastEval,termEval,Int.cast_one,one_mul,add_zero,keyEval_of,Fin.prod_univ_add (a:=3) (b:=3),Fin.append_left,Fin.append_right,pow_zero,Finset.prod_const_one,mul_one]

def prepackSource (A E:OldPMat) (i:Fin 60):OldPMat:=fun k j=>if k=i then A i j else E k j
def prepackDAGCheck (A50:LMat 3 3 10) (E:LMat 3 3 60) (tr:Fin 60→TraceRow 3 3 60)
    (AP EP:OldPMat) (TP:Fin 60→OldPTrace) (i:Fin 60):Bool:=
  ((tr i).all fun t=>t.1 ≤ i) && prepackTrace (tr i) (TP i) &&
  ((List.finRange 60).all fun j=>fastEq (prepackTraceEntry (prepackSource AP EP i) j (TP i)) (mergeMul prepackMon8 (EP i j))) &&
  ((List.finRange 60).all (oldDAGTargetCellG A50 E i))

/-- The extra source/weight certificates are explicit and fully checked.
No prepacked integer arithmetic is accepted on trust. -/
theorem prepack_row_evaluation (A0:LMat 3 3 60) (A50:LMat 3 3 10) (E:LMat 3 3 60)
    (tr:Fin 60→TraceRow 3 3 60) (AP EP:OldPMat) (TP:Fin 60→OldPTrace) (i:Fin 60)
    (x y:Fin 3→K) (hx:∀k,x k≠0)
    (hA:prepackRow A0 AP i=true) (hE:∀k,prepackRow E EP k=true)
    (h:prepackDAGCheck A50 E tr AP EP TP i=true):OldRowEvaluation A0 A50 E tr i x y:=by
  have h0:=Bool.and_eq_true_iff.mp h
  have h1:=Bool.and_eq_true_iff.mp h0.1
  have h2:=Bool.and_eq_true_iff.mp h1.1
  have hT:=Bool.and_eq_true_iff.mp h2.2
  have he:TP i=(tr i).map fun t=>(t.1,shiftPoly 8 t.2):=of_decide_eq_true hT.2
  refine ⟨fun t ht=>by simpa using List.all_eq_true.mp h2.1 t ht,?_,fun j=>List.all_eq_true.mp h0.2 j (by simp)⟩
  intro j
  have hc:=fastEq_sound (Fin.append x y) (List.all_eq_true.mp h1.2 j (by simp))
  have hP:∀t∈tr i,fastEval (Fin.append x y) (prepackSource AP EP i t.1 j)=
      shiftScale x 8*eval x y (oldDAGSourceG A0 E i t.1 j):=by
    intro t ht
    by_cases hti:t.1=i
    · simpa [oldDAGSourceG,prepackSource,hti] using prepackCell_sound A0 AP i j (List.all_eq_true.mp hA j (by simp)) x y hx
    · simpa [oldDAGSourceG,prepackSource,hti] using prepackCell_sound E EP t.1 j (List.all_eq_true.mp (hE t.1) j (by simp)) x y hx
  rw [he,prepackTraceEntry_eval (oldDAGSourceG A0 E i) (prepackSource AP EP i) j (tr i) x y hx hT.1 hP,
    mergeMul_eval,prepackMon8_eval,prepackCell_sound E EP i j (List.all_eq_true.mp (hE i) j (by simp)) x y hx] at hc
  exact mul_left_cancel₀ (pow_ne_zero 2 (shiftScale_ne x hx 8)) (by simpa [pow_two,mul_assoc] using hc)
end M3Graph.R09
#print axioms M3Graph.R09.prepack_row_evaluation
