import BOffExprFastPack


/- SOURCE AllOffdiagExprMemo.lean -/
namespace M3AllOffdiag
open M3Graph.R09Loc.Fast

/-- The arithmetic is unchanged. Materializing each tiny matrix and its
diagonal-elimination intermediate lets the exact interpreter reuse
already normalized polynomial entries instead of re-expanding them. -/
abbrev EGrid:=Array (Array EPoly)
abbrev EBank:=Array EGrid
def mkGrid (A:Mat3 EPoly):EGrid:=#[#[A 0 0,A 0 1,A 0 2],#[A 1 0,A 1 1,A 1 2],#[A 2 0,A 2 1,A 2 2]]
def gridGet (A:EGrid):Mat3 EPoly:=fun i j=>(A[i.val]?.getD #[])[j.val]?.getD 0
theorem gridGet_mk (A:Mat3 EPoly):gridGet (mkGrid A)=A:=by
  funext i j
  fin_cases i <;>fin_cases j <;>rfl
def mkBank (D:Fin 3→EGrid):EBank:=#[D 0,D 1,D 2]
def bankGet (D:EBank) (j:Fin 3):EGrid:=D[j.val]?.getD #[]
theorem bankGet_mk (D:Fin 3→EGrid) (j:Fin 3):bankGet (mkBank D) j=D j:=by
  fin_cases j <;>rfl
def gridMul (A B:EGrid):EGrid:=mkGrid (mul3 (gridGet A) (gridGet B))
theorem gridGet_mul (A B:EGrid):gridGet (gridMul A B)=mul3 (gridGet A) (gridGet B):=
  gridGet_mk _
def gridTr (A:EGrid):EGrid:=mkGrid (tr3 (gridGet A))
theorem gridGet_tr (A:EGrid):gridGet (gridTr A)=tr3 (gridGet A):=gridGet_mk _

def memoMixedQ (e:Bool) (t:Fin 3) (p:EPoly) (a b:Fin 4) (x z:EPoly):EGrid:=
  gridMul (gridMul (mkGrid (shearB e a x)) (mkGrid (baseW e t p))) (gridTr (mkGrid (shearA e b z)))
def memoMixedD (e:Bool) (a b:Fin 4) (x z:EPoly) (j:Fin 3):EGrid:=
  gridMul (gridMul (mkGrid (shearB e a x)) (mkGrid (dyad e j))) (gridTr (mkGrid (shearA e b z)))
theorem memoMixedQ_eq (e:Bool) (t:Fin 3) (p:EPoly) (a b:Fin 4) (x z:EPoly):
    gridGet (memoMixedQ e t p a b x z)=mixedQ e t p a b x z:=by
  simp only [memoMixedQ,gridGet_mul,gridGet_tr,gridGet_mk,mixedQ]
theorem memoMixedD_eq (e:Bool) (a b:Fin 4) (x z:EPoly) (j:Fin 3):
    gridGet (memoMixedD e a b x z j)=mixedD e a b x z j:=by
  simp only [memoMixedD,gridGet_mul,gridGet_tr,gridGet_mk,mixedD]

def memoElim (Q:EGrid) (D:EBank):EGrid:=
  let Δ:=mkGrid (delta (fun j=>gridGet (bankGet D j)))
  let A:=mkGrid (adj3 (gridGet Δ))
  let d:=det3 (gridGet Δ)
  let c0:=gridGet A 0 0*gridGet Q 0 0+gridGet A 0 1*gridGet Q 1 1+gridGet A 0 2*gridGet Q 2 2
  let c1:=gridGet A 1 0*gridGet Q 0 0+gridGet A 1 1*gridGet Q 1 1+gridGet A 1 2*gridGet Q 2 2
  let c2:=gridGet A 2 0*gridGet Q 0 0+gridGet A 2 1*gridGet Q 1 1+gridGet A 2 2*gridGet Q 2 2
  mkGrid (fun h g=>d*gridGet Q h g-c0*gridGet (bankGet D 0) h g-c1*gridGet (bankGet D 1) h g-c2*gridGet (bankGet D 2) h g)
theorem memoElim_eq (Q:EGrid) (D:EBank):
    gridGet (memoElim Q D)=eliminateDiag (gridGet Q) (fun j=>gridGet (bankGet D j)):=by
  simp only [memoElim,gridGet_mk,eliminateDiag]

def memoY (e:Bool) (t:Fin 3) (p:EPoly) (a b:Fin 4) (x z:EPoly):EGrid:=
  memoElim (memoMixedQ e t p a b x z) (mkBank (memoMixedD e a b x z))
theorem memoY_eq (e:Bool) (t:Fin 3) (p:EPoly) (a b:Fin 4) (x z:EPoly):
    gridGet (memoY e t p a b x z)=Y e t p a b x z:=by
  simp only [memoY,memoElim_eq,memoMixedQ_eq,bankGet_mk,memoMixedD_eq,Y]
def memoTerminal (e:Bool) (a b c:Fin 4) (p x y z:EPoly):EPoly:=
  let A:=memoY e 0 p a c x z
  let B:=memoY e 1 p b a y x
  let C:=memoY e 2 p c b z y
  cubicOffdiag (gridGet A) (gridGet B) (gridGet C)
theorem memoTerminal_eq (e:Bool) (a b c:Fin 4) (p x y z:EPoly):
    memoTerminal e a b c p x y z=terminalPoly e a b c p x y z:=by
  simp only [memoTerminal,memoY_eq,terminalPoly]

def exprMemoCheck (e:Bool) (a b c:Fin 4):Bool:=
  (compileE (memoTerminal e a b c (EPoly.var 0) (EPoly.var 1) (EPoly.var 2) (EPoly.var 3))).isEmpty
theorem exprMemoCheck_sound {K:Type*} [Field K] (e:Bool) (a b c:Fin 4) (h:exprMemoCheck e a b c=true)
    (p x y z:K):terminalPoly e a b c p x y z=0:=by
  exact exprTerminalCheck_sound e a b c (by simpa only [exprMemoCheck,memoTerminal_eq,exprTerminalCheck] using h) p x y z
end M3AllOffdiag
#print axioms M3AllOffdiag.memoTerminal_eq
#print axioms M3AllOffdiag.exprMemoCheck_sound
