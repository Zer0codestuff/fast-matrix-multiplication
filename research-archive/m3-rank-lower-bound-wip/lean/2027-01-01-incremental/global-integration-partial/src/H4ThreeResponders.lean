import H4ResponderDefs
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_h4_three_responders_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:H4MatchedGauge T S.S) (probe:Fin 2→Fin 3→SourceField K)
    (hp:LinearIndependent (SourceField K) probe) (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (hThree:3≤(symbolicH4Responders S.S D probe).card):False := by
  let R:=Submodule.span (SourceField K) (Set.range (symbolicH4Pair S.S D probe))
  have hCap:Module.finrank (SourceField K) R≤2:=chainResponsePair_cap (symbolicTape T) (symbolicTape_exact hm.1) hi
    (symbolicSource K) (symbolicSource_ne_zero K) S.S.C S.S.hCI S.S.hCm
    (rationalRowGauge S.S.A) S.S.r (rationalRowGauge_test T S.S) D.c0 D.c1 D.c2 D.hPair0 D.hPair1 probe he
  obtain ⟨j0,j1,j2,h0,h1,h2,h01,h02,h12⟩:=Finset.two_lt_card_iff.mp (by omega:2<(symbolicH4Responders S.S D probe).card)
  obtain ⟨i0,hi0,hw0,hR0⟩:=(Finset.mem_filter.mp h0).2
  obtain ⟨i1,hi1,hw1,hR1⟩:=(Finset.mem_filter.mp h1).2
  obtain ⟨i2,hi2,hw2,hR2⟩:=(Finset.mem_filter.mp h2).2
  let B0:=(symbolicH4Pair S.S D probe i0).1
  let B1:=(symbolicH4Pair S.S D probe i1).1
  let B2:=(symbolicH4Pair S.S D probe i2).1
  have hmem(i:I)(hw:S.S.w i≠0):affineBlockPair (S.S.t (S.S.g i)) (symbolicH4Pair S.S D probe i).1∈R:=by
    rw [←symbolic_h4_active_pair S D probe i hw]
    exact Submodule.subset_span ⟨i,rfl⟩
  have hh:=common_affineBlockPair R hCap (S.S.t j0) (S.S.t j1) (S.S.t j2)
    (fun h=>h01 (S.S.ht h)) (fun h=>h02 (S.S.ht h)) (fun h=>h12 (S.S.ht h))
    B0 B1 B2 hR0 hR1 hR2 (hi0 ▸ hmem i0 hw0) (hi1 ▸ hmem i1 hw1) (hi2 ▸ hmem i2 hw2)
  have hAll(i:I):∃a b:SourceField K,symbolicH4Pair S.S D probe i=(a • B2,b • B2):=
    hh _ (Submodule.subset_span ⟨i,rfl⟩)
  by_cases hB:B2.det=0
  · exact symbolic_h4_common_singular_block_impossible hm hi S.S D probe hp he B2 hB hAll
  · exact symbolic_h4_common_invertible_block_impossible hm hi hAtoms S.S D probe hp he B2 hB hAll

set_option pp.fullNames true
#print axioms symbolic_h4_three_responders_impossible
end M3Integration
