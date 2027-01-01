import BR09AssignedCellsPack


/- SOURCE R09TerminalSpecialize.lean -/
namespace M3Graph.R09Loc
open scoped BigOperators
open M3MixedLaurent
abbrev LP:=M3Laurent.Poly 3
def lpower (p:LP):Nat→LP
  | 0=>M3Laurent.one 3
  | n+1=>M3Laurent.times p (lpower p n)
def lprod :List LP→LP
  | []=>M3Laurent.one 3
  | p::ps=>M3Laurent.times p (lprod ps)
def lsum :List LP→LP
  | []=>[]
  | p::ps=>M3Laurent.plus p (lsum ps)

def terminalBase {K:Type*} [Field K] (mixed:Bool) (x:Fin 3→K):Fin 3→K:=
  if mixed then ![1,x 1,x 2] else x

def terminalShearPoly (mixed:Bool):Fin 3→LP:=
  if mixed then ![[],[],M3Laurent.minus (M3Laurent.one 3) (M3R09Linear.parameter 2)] else fun _=>[]

def specializeTerm (mixed:Bool) (t:Term 3 3):LP:=
  M3Laurent.times [(fun i=>if mixed && i==0 then 0 else t.1.1 i,t.2)]
    (lprod ((List.finRange 3).map fun i=>lpower (terminalShearPoly mixed i) (t.1.2 i)))
def specializeTerminal (mixed:Bool) (p:MP):LP:=lsum (p.map (specializeTerm mixed))

variable {K:Type*} [Field K]
theorem lpower_eval (x:Fin 3→K) (hx:∀i,x i≠0) (p:LP) (n:Nat):
    M3Laurent.eval x (lpower p n)=M3Laurent.eval x p^n:=by
  induction n with
  | zero=>simp [lpower]
  | succ n ih=>simp [lpower,M3Laurent.eval_times x hx,ih,pow_succ']
theorem lprod_eval (x:Fin 3→K) (hx:∀i,x i≠0) (L:List LP):
    M3Laurent.eval x (lprod L)=(L.map (M3Laurent.eval x)).prod:=by
  induction L with
  | nil=>simp [lprod]
  | cons p ps ih=>simp [lprod,M3Laurent.eval_times x hx,ih]
theorem lsum_eval (x:Fin 3→K) (L:List LP):
    M3Laurent.eval x (lsum L)=(L.map (M3Laurent.eval x)).sum:=by
  induction L with
  | nil=>rfl
  | cons p ps ih=>simp [lsum,ih]

def terminalShear {K:Type*} [Field K] (mixed:Bool) (x:Fin 3→K):Fin 3→K:=
  if mixed then ![0,0,1-x 2] else fun _=>0

theorem terminalShear_eval (mixed:Bool) (x:Fin 3→K):
    (fun i=>M3Laurent.eval x (terminalShearPoly mixed i))=terminalShear mixed x:=by
  funext i
  cases mixed <;>fin_cases i <;>
    simp [terminalShearPoly,terminalShear,M3R09Linear.parameter,M3Laurent.eval,
      M3Laurent.evalTerm,M3Laurent.evalMon,Fin.prod_univ_three]

theorem specializeTerm_eval (mixed:Bool) (x:Fin 3→K) (hx:∀i,x i≠0) (t:Term 3 3):
    M3Laurent.eval x (specializeTerm mixed t)=evalTerm (terminalBase mixed x) (terminalShear mixed x) t:=by
  simp only [specializeTerm,M3Laurent.eval_times x hx,lprod_eval x hx,List.map_map]
  have he:((List.finRange 3).map (M3Laurent.eval x ∘ fun i=>lpower (terminalShearPoly mixed i) (t.1.2 i)))=
      (List.finRange 3).map (fun i=>terminalShear mixed x i ^ t.1.2 i):=by
    apply List.map_congr_left
    intro i hi
    change M3Laurent.eval x (lpower (terminalShearPoly mixed i) (t.1.2 i))=_
    rw [lpower_eval x hx,congrFun (terminalShear_eval mixed x) i]
  rw [he,←List.ofFn_eq_map,List.prod_ofFn]
  simp [M3Laurent.eval,M3Laurent.evalTerm,M3Laurent.evalMon,evalTerm,evalMon]
  cases mixed <;>simp [terminalBase,Fin.prod_univ_three] <;>ring

theorem specializeTerminal_eval (mixed:Bool) (x:Fin 3→K) (hx:∀i,x i≠0) (p:MP):
    M3Laurent.eval x (specializeTerminal mixed p)=eval (terminalBase mixed x) (terminalShear mixed x) p:=by
  induction p with
  | nil=>rfl
  | cons t ts ih=>
    simp only [specializeTerminal,List.map_cons,lsum,M3Laurent.eval_plus,eval]
    rw [show lsum (ts.map (specializeTerm mixed))=specializeTerminal mixed ts from rfl,ih,specializeTerm_eval mixed x hx]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.specializeTerminal_eval
