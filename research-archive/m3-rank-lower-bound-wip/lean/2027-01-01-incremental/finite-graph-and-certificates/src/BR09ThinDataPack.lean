import BR09ThinBasisPack


/- SOURCE R09ThinCheckData.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent M3R09Linear
open scoped BigOperators
variable {K:Type*} [Field K] [M3R09Linear.LinearCertificate]
def thinAssigned (mixed:Bool) (t:Fin 3):List (Fin 12):=
  if t=0 then [0,1,2,3,4,5,6,7,10,11]
  else if t=1 then if mixed then [] else [0,1,2,3,4,5,6,7,8,9]
  else [0,1,2,5,6,7,8,9,10,11]

def nextMode (t:Fin 3):Fin 3:=⟨(t.val+1)%3,Nat.mod_lt _ (by decide)⟩
def prevMode (t:Fin 3):Fin 3:=⟨(t.val+2)%3,Nat.mod_lt _ (by decide)⟩
def probeExpr (s:Fin 12) (t:Fin 3) (j a b:Fin 9):MP:=
  if t=0 then assignedCellExpr s j a b
  else if t=1 then assignedCellExpr s b j a else assignedCellExpr s a b j

def probeCheck (mixed:Bool) (s:Fin 12) (t:Fin 3) (j:Fin 9) (a b:Nat):Bool:=
  M3Laurent.eqCheck (specializeTerminal mixed (probeExpr s t j ⟨a%9,Nat.mod_lt _ (by decide)⟩
    ⟨b%9,Nat.mod_lt _ (by decide)⟩)) []
def oldThinCheck (mixed:Bool) (t:Fin 3) (s:Fin 12):Bool:=
  ([3,6]:List (Fin 9)).all fun j=>
    ((spaceAt (3*s.val+(nextMode t).val)).free).all fun a=>
      ((spaceAt (3*s.val+(prevMode t).val)).free).all fun b=>probeCheck mixed s t j a b
def thinChecks (mixed:Bool) (t:Fin 3):Bool:=
  (thinAssigned mixed t).all (oldThinCheck mixed t)

end M3Graph.R09Loc
