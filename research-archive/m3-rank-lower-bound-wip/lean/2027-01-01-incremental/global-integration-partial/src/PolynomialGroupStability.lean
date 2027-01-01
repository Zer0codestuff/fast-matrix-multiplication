import PolynomialAllSubsetRanks

/-! Projective group membership (including zero columns) is stable
on the common rank-open of every literal subfamily. The symbolic
field need not be algebraically closed. -/
noncomputable section
open Classical
namespace M3Integration
open MvPolynomial Module
variable {K σ V I:Type*} [Field K] [Finite σ] [Fintype V] [Fintype I] [DecidableEq I]

def polynomialFamilyRankStable (M:V→I→MvPolynomial σ K) (eta:σ→K):Prop:=
  ∀ H:Finset I,
      Module.finrank K (Submodule.span K (Set.range fun j:↥H=>specializedColumns M eta j.val))=
      Module.finrank (PolyFraction σ K) (Submodule.span (PolyFraction σ K)
        (Set.range fun j:↥H=>symbolicColumns M j.val))

theorem polynomial_rankStable_zero_iff
    (M:V→I→MvPolynomial σ K) (eta:σ→K) (h:polynomialFamilyRankStable M eta) (i:I) :
    specializedColumns M eta i=0↔symbolicColumns M i=0 := by
  have hh:=h {i}
  rw [finite_single_family_span,finite_single_family_span] at hh
  rw [←singleton_span_rank_zero_iff (F:=K),←singleton_span_rank_zero_iff (F:=PolyFraction σ K),hh]

theorem polynomial_rankStable_line_iff
    (M:V→I→MvPolynomial σ K) (eta:σ→K) (h:polynomialFamilyRankStable M eta)
    (i j:I) (hi:symbolicColumns M i≠0) :
    specializedColumns M eta j∈K∙specializedColumns M eta i↔
      symbolicColumns M j∈(PolyFraction σ K)∙symbolicColumns M i := by
  have hh:=h {i,j}
  rw [finite_pair_family_span,finite_pair_family_span] at hh
  have h0:specializedColumns M eta i≠0:=fun hz=>hi ((polynomial_rankStable_zero_iff M eta h i).mp hz)
  rw [←pair_span_rank_one_iff _ _ h0,←pair_span_rank_one_iff _ _ hi,hh]

set_option pp.fullNames true
#print axioms polynomial_rankStable_zero_iff
#print axioms polynomial_rankStable_line_iff
end M3Integration
