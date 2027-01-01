import HinvMappedNativeTests
import ScalarExtensionSpanRank

/-! Coordinate extension keeps the exact independent two-probe
annihilator, as well as native zero-product support. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem extendedSymbolicSource_nonzero (K:Type*) [Field K]:
    extendedSymbolicSource K≠0 := by
  intro hz
  apply symbolicSource_ne_zero K
  funext j
  exact (sourceClosureEmbedding K).injective (by simpa [extendedSymbolicSource] using congrFun hz j)

def mappedHinvProbe (p:Fin 2→Fin 3→SourceField K):Fin 2→Fin 3→SourceClosure K:=
  fun j q=>sourceClosureEmbedding K (p j q)

theorem mapped_hinv_probe_independent (p:Fin 2→Fin 3→SourceField K)
    (hp:LinearIndependent (SourceField K) p):LinearIndependent (SourceClosure K) (mappedHinvProbe p):=
  vector_family_scalar_independent (sourceClosureEmbedding K) p hp

theorem mapped_hinv_probe_ann (p:Fin 2→Fin 3→SourceField K)
    (hAnn:∀j,dotProduct (p j) (symbolicSource K)=0):
    ∀j,dotProduct (mappedHinvProbe p j) (extendedSymbolicSource K)=0:=by
  intro j
  let e:=sourceClosureEmbedding K
  change (∑q,e (p j q)*e (symbolicSource K q))=0
  simp only [←map_mul,←map_sum]
  change e (dotProduct (p j) (symbolicSource K))=0
  rw [hAnn,map_zero]

theorem mapped_hinv_response_exists
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (S:RationalZeroStationData T) (D:HinvCoordinateChart (mappedHinvRows S) (mappedHinvGauge S))
    (p:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) p)
    (hAnn:∀j,dotProduct (p j) (symbolicSource K)=0):
    ∃ b:Fin 2→Fin 4×Fin 2→SourceClosure K,
      Submodule.span (SourceClosure K) (Set.range b)=Submodule.span (SourceClosure K) (Set.range (chartResponseColumn
        (extendedSymbolicTape T) (extendedSymbolicSource K) D (mappedHinvProbe p)))∧
      ∀ X:D.N,∀ u s:Fin 3→SourceClosure K,u≠0→s≠0→X.val=Matrix.vecMulVec s u→
        (normalPairFrame D.N D.B b X).det≠0 := by
  apply moving_response_frame_exists (extendedSymbolicTape T)
    ((symbolicTape_exact hm.1).map (sourceClosureEmbedding K)) hi (extendedSymbolicSource K)
    (extendedSymbolicSource_nonzero K) (mappedHinvTestBank S)
    (mapped_hinv_test_bank_mem S) (mapped_hinv_test_bank_dim S) D.N
    (mapped_hinv_chart_annihilator S D) D.B (mappedHinvProbe p)
    (mapped_hinv_probe_ann p hAnn) (mapped_hinv_probe_independent p hp)
  intro u hu B hz
  exact symbolic_support_zeroFree_extension hm hi hAtoms (sourceClosureEmbedding K) u B hu hz

set_option pp.fullNames true
#print axioms extendedSymbolicSource_nonzero
#print axioms mapped_hinv_probe_independent
#print axioms mapped_hinv_probe_ann
#print axioms mapped_hinv_response_exists
end M3Integration
