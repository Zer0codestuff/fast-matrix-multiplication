import FirstConductorIntegration
import TwoConductorsM3

/-! Exact arithmetic case reduction once second-conductor dimension
at most one has been discharged. The difficult t≥2 terminal is not
assumed as a global theorem here; it remains an explicit premise. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem actual_low_atom_conductor_cases
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (eta u0:Fin 3→K) (heta:eta≠0) (hn:∀ i,T.maskLin eta u0 i=1)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta) (hcol:MMRank.MatrixColumnGeneric T.U eta)
    (hray:SplitSupportRayGeneric T eta) (hplane:EvalPlaneCapacity T eta)
    (hAtoms:(cAtoms T).card≤1) (he:Module.finrank K (T.conductorE eta)≤5)
    (ht:Module.finrank K (conductor (T.zeroBetaCode eta) (T.maskSpace eta))≤1) :
    let d:=Module.finrank K (T.conductorD eta)
    let e:=Module.finrank K (T.conductorE eta)
    let t:=Module.finrank K (conductor (T.zeroBetaCode eta) (T.maskSpace eta))
    (t=0 ∧ d=3 ∧ e=5) ∨ (t=1 ∧ d=2 ∧ e=4) ∨
    (t=1 ∧ d=2 ∧ e=5) ∨ (t=1 ∧ d=3 ∧ e=5) := by
  have h1:(1:I→K)∈T.maskSpace eta:=⟨u0,funext hn⟩
  have hdt:=hm.1.twoConductorsM3 (by decide) (by decide) (by decide) hi eta heta h1
  have hd:2≤Module.finrank K (T.conductorD eta):=by omega
  have hde:=first_conductor_growth_actual_fin3 hm hi eta u0 heta hn hdir hcol hray hplane hAtoms hd
  dsimp only
  omega

set_option pp.fullNames true
#print axioms actual_low_atom_conductor_cases
end M3Integration
