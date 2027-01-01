import SymbolicNativeTape
import GenericPairProjection
import SymbolicInactiveBank

/-! Literal V pairs remain independently projected modulo the
rational generic source, by the actual finite wedge-minor theorem.
No moving coefficient can turn an independent literal pair into
a single projected direction. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem wedgeEntryPolynomial_symbolic (A:MatThree K) (j:WedgeCoord) :
    algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (wedgeEntryPolynomial A j)=
    columnWedge (symbolicSource K) (A.map (sourceEmbedding K)) j := by
  simp [wedgeEntryPolynomial,columnWedge,symbolicSource,sourceEmbedding,map_mul,map_sub]

theorem symbolic_wedge_nonzero (A:MatThree K) (hA:A≠0):
    columnWedge (symbolicSource K) (A.map (sourceEmbedding K))≠0 := by
  obtain ⟨r,s,hrs⟩:∃ r s:Fin 3,A r s≠0:=by
    by_contra! h
    apply hA
    ext r s
    exact h r s
  let p:=if r=0 then (1:Fin 3) else 0
  have hp:p≠r:=by
    by_cases h:r=0
    · simp [p,h]
    · simpa [p,h] using Ne.symm h
  let j:WedgeCoord:=(p,r,s)
  have hp0:wedgeEntryPolynomial A j≠0:=by
    intro hz
    have hh:=congrArg (eval (Pi.single p (1:K))) hz
    rw [wedgeEntryPolynomial_eval,map_zero] at hh
    simp [columnWedge,j,Pi.single_apply,hp,Ne.symm hp] at hh
    exact hrs hh
  intro hz
  apply hp0
  apply IsFractionRing.injective (MvPolynomial (Fin 3) K) (SourceField K)
  rw [map_zero,wedgeEntryPolynomial_symbolic,hz]
  rfl

theorem symbolic_wedge_pair_independent (A B:MatThree K)
    (hAB:LinearIndependent K (![A,B]:Fin 2→MatThree K)) :
    LinearIndependent (SourceField K)
      (![columnWedge (symbolicSource K) (A.map (sourceEmbedding K)),
         columnWedge (symbolicSource K) (B.map (sourceEmbedding K))]:Fin 2→WedgeCoord→SourceField K) := by
  obtain ⟨p,hp⟩:=independent_pair_some_standard_wedge A B hAB
  obtain ⟨i,j,hij⟩:=independent_pair_minor_nonzero _ _ hp
  have hpoly:wedgeMinorPolynomial A B i j≠0:=by
    intro hz
    have hh:=congrArg (eval (Pi.single p (1:K))) hz
    rw [wedgeMinorPolynomial_eval,map_zero] at hh
    exact hij hh
  have hmap:algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (wedgeMinorPolynomial A B i j)≠0:=by
    intro hz
    exact hpoly (IsFractionRing.injective (MvPolynomial (Fin 3) K) (SourceField K) (hz.trans (map_zero _).symm))
  have hh:columnWedge (symbolicSource K) (A.map (sourceEmbedding K)) i*
      columnWedge (symbolicSource K) (B.map (sourceEmbedding K)) j-
      columnWedge (symbolicSource K) (A.map (sourceEmbedding K)) j*
      columnWedge (symbolicSource K) (B.map (sourceEmbedding K)) i≠0:=by
    simpa [wedgeMinorPolynomial,map_sub,map_mul,wedgeEntryPolynomial_symbolic] using hmap
  letI : Infinite (SourceField K):=Infinite.of_injective (sourceEmbedding K) (sourceEmbedding K).injective
  exact pair_minor_nonzero_independent _ _ _ _ hh

theorem symbolic_wedge_prop_literal (A B:MatThree K) (hB:B≠0)
    (h:columnWedge (symbolicSource K) (A.map (sourceEmbedding K))∈
      (SourceField K)∙columnWedge (symbolicSource K) (B.map (sourceEmbedding K))) :
    A∈K∙B := by
  by_contra hn
  have hLI:LinearIndependent K (![B,A]:Fin 2→MatThree K):=
    (LinearIndependent.pair_iff' hB).mpr (fun c he=>hn (Submodule.mem_span_singleton.mpr ⟨c,he⟩))
  have hh:=symbolic_wedge_pair_independent B A hLI
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  exact (LinearIndependent.pair_iff' (symbolic_wedge_nonzero B hB)).mp hh c hc

set_option pp.fullNames true
#print axioms wedgeEntryPolynomial_symbolic
#print axioms symbolic_wedge_nonzero
#print axioms symbolic_wedge_pair_independent
#print axioms symbolic_wedge_prop_literal
end M3Integration
