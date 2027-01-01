import R776FiveStationData
import OneMissSelector

noncomputable section
namespace M3Critical776
open M3Single222 M3OneMiss M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "Tape" => Tape730 (K:=K)

theorem FiveStation776.no_selector {T:Tape} (D:FiveStation776 T) (h:T.BrentExact)
    (q p:Fin 3→K) (hq:q≠0) (hp:p≠0) (hα:T.alpha (Matrix.vecMulVec q p) D.X=1)
    (hs:∀i∉D.I₀,i≠D.X→T.alpha (Matrix.vecMulVec q p) i=0):False:=by
  let S:=D.S
  have hplane:∀i∈D.I₀,wRow T S.r i=0:=by
    intro i hi
    rw [D.planeEq,mem_planeLabels] at hi
    exact hi
  exact one_miss_selector_impossible h S.a S.r q p (S.t 0) (S.b 0)
    S.aNZ S.rNZ hq hp (S.tNZ 0) (S.bNZ 0) S.C3 D.I₀ (S.B 0) hplane (S.Beq 0) (S.Bcard 0) D.missSub
    D.X (by rw [S.Ceq];exact D.Xold) hα hs
    (S.q 0) (S.p 0) (S.q 1) (S.p 1) (S.qNZ 0) (S.pNZ 0) (S.qNZ 1) (S.pNZ 1)
    (S.A3 0) (S.A3 1) S.Arows
    (by rw [S.Aeq];exact D.XnotA0) (by rw [S.Aeq];exact D.XnotA1)
    (by intro G hG;rw [S.Aeq,S.Aeq];exact S.Acover G hG)
    (by intro i hi;rw [S.Aeq,S.Aeq];exact D.extras i hi)


#print axioms FiveStation776.no_selector
end M3Critical776
