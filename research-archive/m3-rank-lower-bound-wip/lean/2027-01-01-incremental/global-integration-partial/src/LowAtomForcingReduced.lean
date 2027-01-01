import LowAtomForcingAssembly
import T1D2E5Exclusion

/-! The d2/e5/t1 branch is now an actual native theorem. Only the
three explicitly named remaining profile exclusions are assumptions.
This is a conditional assembly, not the global result. -/
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
universe u
variable {I:Type u} [Fintype I] [DecidableEq I]

structure RemainingLowAtomProfiles (I:Type u) [Fintype I] [DecidableEq I] where
  zero : ∀ (K:Type u) [Field K] [IsAlgClosed K]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u0:Fin 3→K)
    (src:LowAtomNormalizedSource T eta u0),
    Module.finrank K (T.secondZ eta)=0→Module.finrank K (T.conductorD eta)=3→
      Module.finrank K (T.conductorE eta)=5→False
  oneFour : ∀ (K:Type u) [Field K] [IsAlgClosed K]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u0:Fin 3→K)
    (src:LowAtomNormalizedSource T eta u0),
    Module.finrank K (T.secondZ eta)=1→Module.finrank K (T.conductorD eta)=2→
      Module.finrank K (T.conductorE eta)=4→False
  oneFiveThree : ∀ (K:Type u) [Field K] [IsAlgClosed K]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u0:Fin 3→K)
    (src:LowAtomNormalizedSource T eta u0),
    Module.finrank K (T.secondZ eta)=1→Module.finrank K (T.conductorD eta)=3→
      Module.finrank K (T.conductorE eta)=5→False

theorem local_forcing_of_three_remaining_profiles (P:RemainingLowAtomProfiles I) :
    AtLeastTwoAtomForcing I := by
  apply local_forcing_of_profile_exclusions
  exact {
    zero:=P.zero
    oneFour:=P.oneFour
    oneFiveThree:=P.oneFiveThree
    oneFiveTwo:=fun K _ _ T eta u0 src ht hd he=>by
      have hh:=src.d2_t1_firstProduct_le_four hd ht
      omega }

set_option pp.fullNames true
#print axioms local_forcing_of_three_remaining_profiles
end M3Integration
