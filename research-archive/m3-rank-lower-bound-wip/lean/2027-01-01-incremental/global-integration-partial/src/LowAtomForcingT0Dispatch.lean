import LowAtomForcingGenericReduced
import SymbolicZeroStationMovingData
import OneStationGenericSource

/-! Explicit next reduced atom-forcing interface. All generic source
selection and numerical-profile work is derived from the exact tape.
The remaining local geometric exclusions are substantial premises,
not axioms or proved terminals. -/
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial Module
universe u
variable {I:Type u} [Fintype I] [DecidableEq I]

structure RemainingT0GeometricTerminals (I:Type u) [Fintype I] [DecidableEq I] where
  zeroMoving : ∀ (K:Type u) [Field K] [IsAlgClosed K]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (P:FixedGenericProfile T) (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (hnone:∀ G:Finset I,¬ CAtom T G) (ht:P.t=0) (hd:P.d=3) (he:P.e=5),
    RationalMovingZeroStation T P hd→False
  oneStation : ∀ (K:Type u) [Field K] [IsAlgClosed K]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u0:Fin 3→K),
    OneStationNormalizedChartData T eta u0→False
  regularOne : ∀ (K:Type u) [Field K] [IsAlgClosed K]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u0:Fin 3→K)
    (src:LowAtomNormalizedSource T eta u0),
    Module.finrank K (T.secondZ eta)=1→Module.finrank K (T.conductorD eta)=2→
      Module.finrank K (T.conductorE eta)=4→False

theorem local_forcing_of_remaining_t0_geometry (H:RemainingT0GeometricTerminals I) :
    AtLeastTwoAtomForcing I := by
  apply local_forcing_of_two_generic_remaining_profiles
  refine ⟨?_,H.regularOne⟩
  intro K _ _ T P hm hi hAtoms ht hd he
  by_cases hn:∀ G:Finset I,¬ CAtom T G
  · obtain ⟨S⟩:=symbolic_zeroStation_moving_data P hm hi hn hd he
    exact H.zeroMoving K T P hm hi hn ht hd he S
  · push Not at hn
    obtain ⟨eta,c,u0,hc,hp,⟨src⟩⟩:=oneStation_normalized_chart_with_open P hm hi hAtoms hn ht hd he 1 one_ne_zero
    exact H.oneStation K (T.rescaleU c) eta u0 src

set_option pp.fullNames true
#print axioms local_forcing_of_remaining_t0_geometry
end M3Integration
