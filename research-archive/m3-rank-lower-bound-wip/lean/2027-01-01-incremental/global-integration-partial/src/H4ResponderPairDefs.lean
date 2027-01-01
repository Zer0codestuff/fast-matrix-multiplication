import H4ResponsePair

/-! Partition the active node set by whether any literal projected
response is nonzero. Three distinct responders yield the common
block terminal; at most two permit the aligned native moments. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def symbolicH4Pair {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (D:H4MatchedGauge T S)
    (probe:Fin 2→Fin 3→SourceField K) (i:I):BlockPair (SourceField K):=
  chainResponsePair (symbolicTape T) (symbolicSource K) probe S.r (rationalRowGauge S.A) D.c0 D.c1 D.c2 i

def symbolicH4Responders {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (D:H4MatchedGauge T S)
    (probe:Fin 2→Fin 3→SourceField K):Finset (Fin S.n):=
  Finset.univ.filter fun j=>∃i,S.g i=j∧S.w i≠0∧(symbolicH4Pair S D probe i).1≠0

set_option pp.fullNames true
#print axioms symbolicH4Pair
#print axioms symbolicH4Responders
end M3Integration
