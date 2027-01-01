import RegularI4GeneralTerminal
import RegularMovingLawGauge
/-! Close the general semi I4 endpoint with the preselected actual
finite polynomial witness, rather than a separate moving-law premise. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem LowAtomNormalizedSource.semi_I4_actual_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta u0:Fin 3→K}
    (sc:I→K) (hsc:∀ i,sc i≠0)
    (src:LowAtomNormalizedSource (T.rescaleU sc) eta u0)
    (hgen:FixedAxesGeneric (T.rescaleU sc) eta) (hCross:FixedCrossAxesGeneric (T.rescaleU sc) eta)
    (hLaw:MovingLawAxesGeneric T eta)
    (hd:Module.finrank K ((T.rescaleU sc).conductorD eta)=2)
    (he:Module.finrank K ((T.rescaleU sc).conductorE eta)=4)
    (ht:Module.finrank K ((T.rescaleU sc).secondZ eta)=1)
    (c:RegularGaugeChart (T.rescaleU sc) eta) (r:RegularResponseRows c.hExact eta c.z regularSemiPlane rankOneDiagonalUnit)
    (h4:((regularOutside ((T.rescaleU sc).gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2))ᶜ).card=4):False:=by
  apply src.semi_I4_general_impossible hgen hCross hd he ht c r h4
  intro a s ha hs h3
  exact movingLawAxes_on_normalized_gauge T eta hLaw sc hsc c.L c.Li c.R c.Ri c.hL c.hLi c.hRi a s ha hs h3

#print axioms LowAtomNormalizedSource.semi_I4_actual_impossible
end M3Atoms
