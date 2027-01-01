import LowAtomForcingReduced
import SymbolicT1E5Terminal

/-! Conditional assembly after freezing the generic numerical profile.
The rational tangent terminal requires this actual generic profile,
not an arbitrary single normalized eta. Only t0 and t1/e4 remain
explicit substantive premises until their native proofs are checked. -/
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
universe u
variable {I:Type u} [Fintype I] [DecidableEq I]

structure RemainingGenericLowAtomProfiles (I:Type u) [Fintype I] [DecidableEq I] where
  zero : ∀ (K:Type u) [Field K] [IsAlgClosed K]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (P:FixedGenericProfile T) (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1),
    P.t=0→P.d=3→P.e=5→False
  oneFour : ∀ (K:Type u) [Field K] [IsAlgClosed K]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u0:Fin 3→K)
    (src:LowAtomNormalizedSource T eta u0),
    Module.finrank K (T.secondZ eta)=1→Module.finrank K (T.conductorD eta)=2→
      Module.finrank K (T.conductorE eta)=4→False

theorem local_forcing_of_two_generic_remaining_profiles (P0:RemainingGenericLowAtomProfiles I) :
    AtLeastTwoAtomForcing I := by
  classical
  intro K _ _ T hI hmax
  by_contra hn
  have hAtoms:(cAtoms T).card≤1:=by omega
  have hm:AtomMaximal T:=hmax.toAtomMaximal
  obtain ⟨P⟩:=fixed_generic_profile hm.1
  obtain ⟨eta,c,u0,hc,hp,⟨src⟩,hprof⟩:=
    exists_lowAtom_profile_source_with_open hm hI hAtoms P.p P.hp
  obtain ⟨hd0,he0,ht0⟩:=P.normalized_dimensions eta hp c hc
  rcases hprof with ⟨ht,hd,he⟩|⟨ht,hd,he⟩|⟨ht,hd,he⟩|⟨ht,hd,he⟩
  · exact P0.zero K T P hm hI hAtoms (ht0.symm.trans ht) (hd0.symm.trans hd) (he0.symm.trans he)
  · exact P0.oneFour K (T.rescaleU c) eta u0 src ht hd he
  · exact symbolic_t1_e5_profile_impossible P hm hI hAtoms (ht0.symm.trans ht) (he0.symm.trans he)
  · exact symbolic_t1_e5_profile_impossible P hm hI hAtoms (ht0.symm.trans ht) (he0.symm.trans he)

set_option pp.fullNames true
#print axioms local_forcing_of_two_generic_remaining_profiles
end M3Integration
