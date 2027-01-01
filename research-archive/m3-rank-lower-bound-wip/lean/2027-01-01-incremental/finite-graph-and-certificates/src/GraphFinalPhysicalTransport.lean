import ProfilePartition
import PhysicalBroadPartial
import Physical223Residual
import Physical333ResidualPriority
import Physical444Exclusion
import PhysicalActiveStab344Exclusion
import PhysicalActiveStab334Exclusion
import OrbitTrim
import BPlanePhysicalFamily
import GlobalTheoremShape
namespace M3Graph
open M3Foundation M3Native M3Atoms M3Integration
universe u
variable {K I:Type u} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I
set_option maxHeartbeats 0

/-- Actual physical finite graph coverage (including stabilizer/priority
normalization), with no assumption on a graph filter. Only the local residual
algebraic exclusions lie outside this theorem. -/
theorem actual_residual_numbering {T:Tape} {s:Counts} (N:PhysicalNumbering T s)
    (h:T.IsMinimal) (hI:Fintype.card I≤21) (hc:2≤s.a∧s.a≤s.b∧s.b≤s.c∧s.c≤5):
    ∃g∈residualKeys s,∃N':PhysicalNumbering T s,N'.family.graph=g:=by
  by_cases h5:s.c=5
  · exact False.elim (N.physical_max5_exclusion h hI ⟨hc.1,hc.2.1,hc.2.2.1,h5⟩)
  have hp:=sortedProfile_complete s hc
  simp [sortedProfiles] at hp
  rcases hp with he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he
  · subst s;simpa [residualKeys,ns222,ns223,ns233,ns333] using N.actual222_residual h hI
  · subst s;simpa [residualKeys,ns222,ns223,ns233,ns333] using N.actual223_residual h hI
  · subst s;simpa [residualKeys,ns222,ns223,ns233,ns333] using N.actual233_residual h hI
  · subst s;simpa [residualKeys,ns222,ns223,ns233,ns333] using N.actual333_residual h hI
  · subst s;exact False.elim (N.physical224_exclusion h hI)
  · subst s;exact False.elim (N.physical234_exclusion h hI)
  · subst s;exact False.elim (N.physical244_exclusion h hI)
  · subst s;exact False.elim (N.physical334_exclusion h hI)
  · subst s;exact False.elim (N.physical344_exclusion h hI)
  · subst s;exact False.elim (N.physical444_exclusion h hI)
  all_goals subst s;exact False.elim (h5 rfl)

/-- The precise low-profile residual obligation for the flagship argument.
It is intentionally explicit, and is not an axiom or a claim that the
remaining algebraic exclusions have yet been established in Lean. -/
def ResidualPhysicalExclusion (I:Type u) [Fintype I] : Prop :=
  ∀ (L:Type u) [Field L] [IsAlgClosed L] [DecidableEq I]
    (T:M3Tape L I) (s:Counts) (N:PhysicalNumbering T s),
    Fintype.card I=21 → ExtensionAtomMaximal T →
    N.family.graph∈residualKeys s → False

/-- Conditional assembly with the literal residual graph exclusion as the
only remaining premise at this layer. Uses the six physical orientations
of the already-certified maximal atom relation, and correct sorted counts. -/
theorem sorted_exclusion_of_residual_physical (he:ResidualPhysicalExclusion I):
    SortedGraphExclusion I:=by
  classical
  intro L hF hL T h21 hm hsort hmin hmax
  let S:=T.rotate.rotate
  have hS:ExtensionAtomMaximal S:=extensionMaximal_rotate T.rotate (extensionMaximal_rotate T hm)
  have hSm:S.IsMinimal:=exact_length21_minimal hS.1 (by decide) (by decide) (by decide) h21.le
  let s:Counts:=⟨(cAtoms S.rotate).card,(cAtoms S.rotate.rotate).card,(cAtoms S).card⟩
  let N:=standardNumbering hSm h21.le
  have hc:2≤s.a∧s.a≤s.b∧s.b≤s.c∧s.c≤5:=by
    simpa [s,S,rotate_three] using (show 2≤(cAtoms T).card∧(cAtoms T).card≤(cAtoms T.rotate).card∧(cAtoms T.rotate).card≤(cAtoms T.rotate.rotate).card∧(cAtoms T.rotate.rotate).card≤5 from ⟨hmin,hsort.1,hsort.2,hmax⟩)
  obtain ⟨g,hg,N',hN'⟩:=actual_residual_numbering N hSm h21.le hc
  exact he L S s N' h21 hS (hN'.symm ▸ hg)
end M3Graph
#print axioms M3Graph.actual_residual_numbering
#print axioms M3Graph.sorted_exclusion_of_residual_physical
