import FoundationIntegration
import FirstConductorActual
import FirstConductorOpen
import FiniteRankoneConductor
import FiniteConductorFromZero

/-! Actual normalized generic first-conductor bridge. All physical
capacity and local plane-word overlap premises are discharged by F's
compiled theorem on a maximal exact rank21 tape. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem actual_zeroStation_base_guards
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (eta u0:Fin 3→K) (heta:eta≠0) (hn:∀ i,T.maskLin eta u0 i=1)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta) (hcol:MMRank.MatrixColumnGeneric T.U eta)
    (hray:SplitSupportRayGeneric T eta) :
    (∀ i,(T.U i).mulVec eta≠0) ∧ Module.finrank K (T.maskSpace eta)=3 ∧
      WordPointCap T eta ∧ PlaneWordMeetsAtom T eta := by
  have hpt:=pointCapacity_actual_fin3 hm.1 hi.le
  refine ⟨?_,?_,wordPointCap_of_columnGeneric hm.1 eta heta u0 hn hcol hpt,
    plane_word_meets_atom_actual_fin3 hm hi eta u0 heta hn hdir hcol hray⟩
  · intro i he
    have h:=hn i
    rw [T.maskLin_dot,he,dotProduct_zero] at h
    exact zero_ne_one h
  · rw [hm.1.finrank_maskSpace eta heta,Fintype.card_fin]

theorem actual_no_zeroStation_finite_conductor
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (eta u0:Fin 3→K) (heta:eta≠0) (hn:∀ i,T.maskLin eta u0 i=1)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta) (hcol:MMRank.MatrixColumnGeneric T.U eta)
    (hray:SplitSupportRayGeneric T eta) (hd:Module.finrank K (T.conductorD eta)=3)
    (he:Module.finrank K (T.conductorE eta)=5) (hnone:∀ G:Finset I,¬ CAtom T G)
    (hfinite:(projectiveGroups (fun i=>Matrix.vecMulVec ((T.U i).mulVec eta)
      (conductorCoordinates T eta hd i))).card≤6) : False := by
  obtain ⟨hne,hM,hpt,hmeet⟩:=actual_zeroStation_base_guards hm hi eta u0 heta hn hdir hcol hray
  exact no_zero_station_finite_conductor (exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le)
    (by decide) (by decide) (pointCapacity_actual_fin3 hm.1 hi.le) eta heta u0 hn hdir hne hM hd he hpt hmeet hnone hfinite

theorem actual_no_zeroStation_finite_locus
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (eta u0:Fin 3→K) (heta:eta≠0) (hn:∀ i,T.maskLin eta u0 i=1)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta) (hcol:MMRank.MatrixColumnGeneric T.U eta)
    (hray:SplitSupportRayGeneric T eta) (hd:Module.finrank K (T.conductorD eta)=3)
    (he:Module.finrank K (T.conductorE eta)=5) (hnone:∀ G:Finset I,¬ CAtom T G)
    (hfinite:(rankOneLines (Submodule.span K (Set.range fun i=>
      Matrix.vecMulVec ((T.U i).mulVec eta) (conductorCoordinates T eta hd i)))).Finite) : False := by
  obtain ⟨hne,hM,hpt,hmeet⟩:=actual_zeroStation_base_guards hm hi eta u0 heta hn hdir hcol hray
  exact no_zero_station_finite_rankone_locus (exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le)
    (by decide) (pointCapacity_actual_fin3 hm.1 hi.le) eta heta u0 hn hdir hne hM hd he hpt hmeet hnone hfinite

set_option pp.fullNames true
#print axioms actual_zeroStation_base_guards
#print axioms actual_no_zeroStation_finite_conductor
#print axioms actual_no_zeroStation_finite_locus
end M3Integration
