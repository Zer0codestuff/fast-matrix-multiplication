import LowAtomForcingGenericReduced

/-! Profile assembly keeping the actual extension-maximality witness
available to the rational moving proof. The previous explicit
conditional assembly is preserved; this interface does not assume
arbitrary normalized-source exclusions for the moving branches. -/
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
universe u
variable {I:Type u} [Fintype I] [DecidableEq I]

structure RemainingExtensionLowAtomProfiles (I:Type u) [Fintype I] [DecidableEq I] where
  zero : ∀ (K:Type u) [Field K] [IsAlgClosed K]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (P:FixedGenericProfile T) (hm:ExtensionAtomMaximal T) (hi:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1),P.t=0→P.d=3→P.e=5→False
  oneFour : ∀ (K:Type u) [Field K] [IsAlgClosed K]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (P:FixedGenericProfile T) (hm:ExtensionAtomMaximal T) (hi:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1),P.t=1→P.d=2→P.e=4→False

theorem local_forcing_of_two_extension_profiles (P0:RemainingExtensionLowAtomProfiles I):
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
  · exact P0.zero K T P hmax hI hAtoms (ht0.symm.trans ht) (hd0.symm.trans hd) (he0.symm.trans he)
  · exact P0.oneFour K T P hmax hI hAtoms (ht0.symm.trans ht) (hd0.symm.trans hd) (he0.symm.trans he)
  · exact symbolic_t1_e5_profile_impossible P hm hI hAtoms (ht0.symm.trans ht) (he0.symm.trans he)
  · exact symbolic_t1_e5_profile_impossible P hm hI hAtoms (ht0.symm.trans ht) (he0.symm.trans he)

set_option pp.fullNames true
#print axioms local_forcing_of_two_extension_profiles
end M3Integration
