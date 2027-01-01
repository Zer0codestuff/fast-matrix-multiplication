import PublicUniverseBridge
import GlobalTheoremShape

/-! The exact arbitrary-field, arbitrary finite-index ordinary AB
interface, with the two current conditional interfaces still explicit.
This is not the final rank theorem until both arguments are proved. -/
noncomputable section
namespace M3Integration
open M3Foundation
open scoped Matrix BigOperators
universe u v
variable {K:Type u} [Field K] {I:Type v} [Fintype I]

theorem ordinaryAB_lower22_of_checked_profiles
    (hforce:AtLeastTwoAtomForcing (ULift.{u} (Fin (Fintype.card I))))
    (hgraph:SortedGraphExclusion (ULift.{u} (Fin (Fintype.card I))))
    (a b : I → (Matrix (Fin 3) (Fin 3) K →ₗ[K] K))
    (W : I → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      A * B = ∑ i, (a i A * b i B) • W i) :
    22≤Fintype.card I := by
  have ht:=ordinaryABTape_exact a b W h
  have hp:=lower22_of_forcing_and_sorted_exclusion hforce hgraph
    (sameUniverseTape (ordinaryABTape a b W)) (sameUniverseTape_exact ht)
  simpa only [sameUniverseIndex_card] using hp

set_option pp.fullNames true
#print axioms ordinaryAB_lower22_of_checked_profiles
end M3Integration
