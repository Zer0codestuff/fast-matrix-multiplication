import BR09PolyCorePack


/- SOURCE MixedTraceCertificate.lean -/
namespace M3MixedLaurent
open scoped BigOperators Matrix
abbrev TraceRow (m l n:Nat):=List (Fin n×Poly m l)
def traceEntry {m l n:Nat} (A:LMat m l n) (j:Fin n):TraceRow m l n→Poly m l
  | []=>[]
  | t::ts=>plus (times t.2 (A t.1 j)) (traceEntry A j ts)

variable {K:Type*} [Field K] {m l n:Nat}
def traceCoeff (x:Fin m→K) (y:Fin l→K) (k:Fin n):TraceRow m l n→K
  | []=>0
  | t::ts=>(if t.1=k then eval x y t.2 else 0)+traceCoeff x y k ts
def traceMat (x:Fin m→K) (y:Fin l→K) (R:Fin n→TraceRow m l n):Matrix (Fin n) (Fin n) K:=
  fun i j=>traceCoeff x y j (R i)

theorem traceEntry_eval (x:Fin m→K) (y:Fin l→K) (hx:∀i,x i≠0)
    (A:LMat m l n) (j:Fin n) (R:TraceRow m l n):
    eval x y (traceEntry A j R)=∑ k,traceCoeff x y k R*eval x y (A k j):=by
  induction R with
  | nil=>simp [traceEntry,traceCoeff,eval]
  | cons t ts ih=>
    simp only [traceEntry,eval_plus,eval_times x y hx,traceCoeff,add_mul,Finset.sum_add_distrib,ih]
    simp [ite_mul]

theorem trace_entry_matrix_mul (x:Fin m→K) (y:Fin l→K) (hx:∀i,x i≠0)
    (A:LMat m l n) (R:Fin n→TraceRow m l n) (i j:Fin n):
    eval x y (traceEntry A j (R i))=(traceMat x y R*evalMat x y A) i j:=by
  simpa [traceMat,evalMat,Matrix.mul_apply] using traceEntry_eval x y hx A j (R i)

end M3MixedLaurent
#print axioms M3MixedLaurent.trace_entry_matrix_mul
