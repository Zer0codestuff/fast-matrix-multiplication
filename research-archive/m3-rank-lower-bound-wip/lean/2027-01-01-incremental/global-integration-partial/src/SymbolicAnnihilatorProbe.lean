import SymbolicZeroStationLowGroups
import RationalSevenGroupExclusion

/-! Any remaining zero-station chart is genuinely moving, has
at most four low directions and at least eight active directions.
This is the exact starting data for the remaining high-fibre proof. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem field_annihilator_exists {F:Type*} [Field F] (eta:Fin 3→F) (h0:eta 0≠0):
    ∃ f theta:Fin 3→F,dotProduct f eta=0∧dotProduct f theta≠0 := by
  let f:Fin 3→F:=![-eta 1,eta 0,0]
  refine ⟨f,Pi.single 1 1,?_,?_⟩
  · rw [dotProduct,Fin.sum_univ_three]
    simp [f]
    ring
  · rwa [dotProduct_single,mul_one]

theorem symbolic_annihilator_exists :
    ∃ f theta:Fin 3→SourceField K,
      dotProduct f (symbolicSource K)=0∧dotProduct f theta≠0 := by
  have h0:(symbolicSource K) 0≠0:=by
    intro hz
    have hp:(Pi.single (0:Fin 3) (1:K):Fin 3→K)≠0:=by
      intro hh;have hh0:=congrFun hh 0;simp at hh0
    apply symbolicSource_dot_fixed_nonzero _ hp
    have he:sourceConstVec (Pi.single (0:Fin 3) (1:K))=Pi.single 0 1:=by
      funext j
      by_cases hj:j=0 <;> simp [sourceConstVec,Pi.single_apply,hj]
    rwa [he,single_dotProduct,one_mul]
  exact field_annihilator_exists _ h0

set_option pp.fullNames true
#print axioms symbolic_annihilator_exists
end M3Integration
