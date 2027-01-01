import ConductorFiniteInterface
import ZeroStationNoZero

/-! Direct contradiction for a zero-station d=3/e=5 conductor whose
coordinate dyad directions number at most six. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I] [Nonempty Q]

theorem no_zero_station_finite_conductor
    {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3)
    (hpoint:PointCapacity T) (eta:Q→K) (heta:eta≠0) (u0:P→K)
    (hn:∀ i,T.maskLin eta u0 i=1)
    (hgen:MMRank.MatrixDirectionGeneric T.U eta)
    (hne:∀ i,(T.U i).mulVec eta≠0)
    (hM:Module.finrank K (T.maskSpace eta)=3)
    (hd:Module.finrank K (T.conductorD eta)=3)
    (he:Module.finrank K (T.conductorE eta)=5)
    (hpt:WordPointCap T eta) (hmeet:PlaneWordMeetsAtom T eta)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (hfinite:(projectiveGroups (fun i=>Matrix.vecMulVec ((T.U i).mulVec eta)
      (conductorCoordinates T eta hd i))).card≤6) : False := by
  have hz:=zero_station_conductor_nozero hm.1 hp hq eta heta u0 hn hpt hmeet hnone
  obtain ⟨G,hG⟩ := conductor_finite_selector_atom hm hp hq hpoint eta hgen hne hM hd he hz hfinite
  exact hnone G hG

#print axioms no_zero_station_finite_conductor
end M3Integration
