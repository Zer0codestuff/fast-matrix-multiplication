import FoundationIntegration

/-! Final theorem shape, conditional on the two substantial outstanding
interfaces (atom forcing and sorted graph exclusions). NOT a proof of
the desired rank lower bound. The conditions cannot be omitted. -/
namespace M3Integration
open M3Foundation M3Atoms
universe u
variable {K:Type u} [Field K] {I:Type u} [Fintype I]

abbrev M3Tape (K:Type u) [Field K] (I:Type u) :=
  MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

def SortedAtomCounts (T:M3Tape K I) : Prop :=
  (cAtoms T).card≤(cAtoms T.rotate).card ∧
    (cAtoms T.rotate).card≤(cAtoms T.rotate.rotate).card

theorem exists_sorted_maximal_orientation (T:M3Tape K I) (h:ExtensionAtomMaximal T) :
    ∃ T':M3Tape K I,ExtensionAtomMaximal T' ∧ SortedAtomCounts T' := by
  rcases count_order_six T with h0|h1|h2|h3|h4|h5
  · exact ⟨T,h,h0⟩
  · refine ⟨T.rotate,extensionMaximal_rotate T h,?_⟩
    simpa [SortedAtomCounts,rotate_three] using h1
  · refine ⟨T.rotate.rotate,extensionMaximal_rotate T.rotate (extensionMaximal_rotate T h),?_⟩
    simpa [SortedAtomCounts,rotate_three] using h2
  · exact ⟨T.reverse,extensionMaximal_reverse T h,h3⟩
  · refine ⟨T.reverse.rotate,extensionMaximal_rotate T.reverse (extensionMaximal_reverse T h),?_⟩
    simpa [SortedAtomCounts,rotate_three] using h4
  · refine ⟨T.reverse.rotate.rotate,
      extensionMaximal_rotate T.reverse.rotate (extensionMaximal_rotate T.reverse (extensionMaximal_reverse T h)),?_⟩
    simpa [SortedAtomCounts,rotate_three] using h5

def AtLeastTwoAtomForcing (I:Type u) [Fintype I] : Prop :=
  ∀ (L:Type u) [Field L] [IsAlgClosed L] (T:M3Tape L I),
    Fintype.card I=21 → ExtensionAtomMaximal T → 2≤(cAtoms T).card

def SortedGraphExclusion (I:Type u) [Fintype I] : Prop :=
  ∀ (L:Type u) [Field L] [IsAlgClosed L] (T:M3Tape L I),
    Fintype.card I=21 → ExtensionAtomMaximal T → SortedAtomCounts T →
    2≤(cAtoms T).card → (cAtoms T.rotate.rotate).card≤5 → False

/-- Conditional assembly of the desired theorem. Both explicit
hypotheses are major still-unformalized mathematical tasks; this
statement is not a certified rank-22 lower bound by itself. -/
theorem lower22_of_forcing_and_sorted_exclusion
    (hforce:AtLeastTwoAtomForcing I) (hgraph:SortedGraphExclusion I)
    (T:M3Tape K I) (hT:T.BrentExact) : 22≤Fintype.card I := by
  classical
  by_contra h22
  have hle:Fintype.card I≤21:=by omega
  have h3:Fintype.card (Fin 3)=3:=by decide
  have h21:=exact_length21 hT h3 h3 h3 hle
  obtain ⟨L,fL,hLA,f,T',hmax⟩:=exists_closed_extensionAtomMaximal T hT
  letI:=fL
  letI:=hLA
  obtain ⟨U,hU,hSorted⟩:=exists_sorted_maximal_orientation T' hmax
  have hC:=hforce L U h21 hU
  have hA:=hforce L U.rotate h21 (extensionMaximal_rotate U hU)
  have hB:=hforce L U.rotate.rotate h21 (extensionMaximal_rotate U.rotate (extensionMaximal_rotate U hU))
  have hnA:(cAtoms U.rotate).Nonempty:=Finset.card_pos.mp (by omega)
  have hnB:(cAtoms U.rotate.rotate).Nonempty:=Finset.card_pos.mp (by omega)
  have hnC:(cAtoms U).Nonempty:=Finset.card_pos.mp (by omega)
  obtain ⟨_,_,hmax5⟩:=allCounts_le_five hU.1 h3 h3 h3 hle hnA hnB hnC
  exact hgraph L U h21 hU hSorted hC hmax5

#print axioms exists_sorted_maximal_orientation
#print axioms lower22_of_forcing_and_sorted_exclusion
end M3Integration
