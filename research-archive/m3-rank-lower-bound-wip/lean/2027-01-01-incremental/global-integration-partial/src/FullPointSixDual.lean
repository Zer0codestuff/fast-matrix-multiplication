import NativeDualSelectors

/-! Exact nine surviving held factors give literal dual first tests.
Three independent columns of those duals provide one-dimensional
evaluation images of the native three-space. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Native Module
abbrev FullPointMat (K:Type*) := Matrix (Fin 3) (Fin 3) K
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem alphaDualBasis_beta_slice
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (G:Finset I) (E:Submodule K (FullPointMat K)) (hE:supported T.rotate.rotate G E)
    (hG:G.card=Fintype.card (Fin 3)*Fintype.card (Fin 3))
    (hU:Module.finrank K (activeU T G)=G.card)
    (B:FullPointMat K) (hB:B∈E) (i:↥G) :
    B*(alphaDualBasis T G hG hU i)=T.beta B i • T.W i := by
  classical
  rw [←h.mul_eq]
  have hsum:(∑ j,(T.alpha (alphaDualBasis T G hG hU i) j*T.beta B j) • T.W j)=
    ∑ j∈G,(T.alpha (alphaDualBasis T G hG hU i) j*T.beta B j) • T.W j:=by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hn
    have hz:T.beta B j=0:=hE B hB j hn
    simp [hz]
  have hsub:(∑ j∈G,(T.alpha (alphaDualBasis T G hG hU i) j*T.beta B j) • T.W j)=
      ∑ j:↥G,(T.alpha (alphaDualBasis T G hG hU i) j*T.beta B j) • T.W j:=
    Finset.sum_subtype G (fun _=>Iff.rfl) (fun j:I=>(T.alpha (alphaDualBasis T G hG hU i) j*T.beta B j) • T.W j)
  rw [hsum,hsub]
  simp_rw [alphaDualBasis_eval T G hG hU]
  simp [ite_mul,ite_smul]


set_option pp.fullNames true
#print axioms alphaDualBasis_beta_slice
end M3Integration
