import BR09LiteralRlargePack
import BZeroAbstractTerminalPack


/- SOURCE R09ZeroTerminal.lean -/
namespace M3Graph.R09Loc
open M3R09Linear M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K] [M3R09Linear.LinearCertificate]
/-- Complete zero-shear terminal, retaining actual literal thin capacity.
No external rank or graph premise remains beyond the exact chart. -/
theorem literal_zero_shear_impossible (p q r:K):¬LiteralHold p q r 0 0 0:=by
  rintro ⟨hp,hq,hr,D,hU,hV,hW⟩
  let X:Fin 3→K:=![p,q,r]
  let U:=basisResidualBank D
  have hX:∀i,X i≠0:=by intro i;fin_cases i <;>simp [X,hp,hq,hr]
  have hmodel (t:Fin 3):SliceModel (U t) (U (t+1)) (U (t+2)) (zeroSliceLM (X t) (X (t+1)) (X (t+2))):=zero_literal_models p q r hp hq hr D hU hV hW t
  have hRlarge (t:Fin 3):6≤(bankSupp (testCode (U t) testR)).card:=by
    have he:(![actualZ D 47,actualZ D 192,actualZ D 202]:Fin 3→K)=terminalShear false X:=by
      funext i;fin_cases i <;>simp [terminalShear,hU,hV,hW]
    exact transformedRlarge X hX false D he t (Or.inl rfl)
  exact zero_model_impossible X hX U hmodel hRlarge
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.literal_zero_shear_impossible

#check @M3Graph.R09Loc.literal_zero_shear_impossible
