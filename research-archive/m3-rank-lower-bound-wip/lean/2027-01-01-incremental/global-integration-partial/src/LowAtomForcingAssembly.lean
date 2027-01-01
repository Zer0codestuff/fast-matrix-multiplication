import GlobalTheoremShape
import CommonSourceCompletePack

/-! Logical assembly of the local low-atom forcing theorem from the
four precise analytic profiles. The profile exclusions are explicit
premises until each native branch is itself kernel-checked. -/
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
universe u
variable {I:Type u} [Fintype I] [DecidableEq I]

structure LowAtomProfileExclusions (I:Type u) [Fintype I] [DecidableEq I] where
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
  oneFiveTwo : ∀ (K:Type u) [Field K] [IsAlgClosed K]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u0:Fin 3→K)
    (src:LowAtomNormalizedSource T eta u0),
    Module.finrank K (T.secondZ eta)=1→Module.finrank K (T.conductorD eta)=2→
      Module.finrank K (T.conductorE eta)=5→False
  oneFiveThree : ∀ (K:Type u) [Field K] [IsAlgClosed K]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u0:Fin 3→K)
    (src:LowAtomNormalizedSource T eta u0),
    Module.finrank K (T.secondZ eta)=1→Module.finrank K (T.conductorD eta)=3→
      Module.finrank K (T.conductorE eta)=5→False

theorem local_forcing_of_profile_exclusions (P:LowAtomProfileExclusions I) : AtLeastTwoAtomForcing I := by
  classical
  intro K _ _ T hI hmax
  by_contra hn
  have hAtoms:(cAtoms T).card≤1:=by omega
  have hm:AtomMaximal T:=hmax.toAtomMaximal
  obtain ⟨eta,c,u0,hc,_,⟨src⟩,hp⟩:=exists_lowAtom_profile_source_with_open hm hI hAtoms (1:MvPolynomial (Fin 3) K) one_ne_zero
  rcases hp with ⟨ht,hd,he⟩|⟨ht,hd,he⟩|⟨ht,hd,he⟩|⟨ht,hd,he⟩
  · exact P.zero K (T.rescaleU c) eta u0 src ht hd he
  · exact P.oneFour K (T.rescaleU c) eta u0 src ht hd he
  · exact P.oneFiveTwo K (T.rescaleU c) eta u0 src ht hd he
  · exact P.oneFiveThree K (T.rescaleU c) eta u0 src ht hd he

variable {K:Type u} [Field K] [IsAlgClosed K]

theorem zero_profile_atom_dichotomy
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hAtoms:(cAtoms T).card≤1) :
    (∀ G:Finset I,¬ CAtom T G) ∨ ∃ (a r:Fin 3→K),a≠0∧r≠0∧
      (activeSlice T (Matrix.vecMulVec a r)).card=3∧
      ∀ G:Finset I,CAtom T G→G=activeSlice T (Matrix.vecMulVec a r) := by
  classical
  by_cases hempty:cAtoms T=∅
  · left
    intro G hG
    have hh: G∈cAtoms T:=(mem_cAtoms T G).mpr hG
    rw [hempty] at hh
    exact (Finset.notMem_empty _) hh
  · right
    obtain ⟨G,hG⟩:=Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨h3,a,r,ha,hr,hActive⟩:=(mem_cAtoms T G).mp hG
    refine ⟨a,r,ha,hr,by rw [hActive];exact h3,?_⟩
    intro H hH
    have hHm:H∈cAtoms T:=(mem_cAtoms T H).mpr hH
    have he:H=G:=Finset.card_le_one_iff.mp hAtoms hHm hG
    exact he.trans hActive.symm

set_option pp.fullNames true
#print axioms local_forcing_of_profile_exclusions
#print axioms zero_profile_atom_dichotomy
end M3Integration
