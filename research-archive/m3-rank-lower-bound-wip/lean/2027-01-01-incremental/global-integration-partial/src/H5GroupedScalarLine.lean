import H5GroupedPhysicalResponse
import H5ScalarJointRestriction

/-! Any one-dimensional nonzero joint restriction detects at most
one node outside its kernel. The exact first two weighted moments
then force every *grouped* response into that kernel, even at an
exceptional node or one where individual responses are nonzero. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F X Y J:Type*} [Field F] [AddCommGroup X] [Module F X] [Module.Finite F X]
  [AddCommGroup Y] [Module F Y] [Fintype J] [DecidableEq J]

theorem scalar_group_sum_in_joint_kernel
    (A B:X→ₗ[F]Y) (hDim:Module.finrank F (jointShortEval A B).range=1)
    (t:J→F) (ht:Function.Injective t) (x:J→X)
    (hRel:∀j,B (x j)=t j • A (x j)) (hSum:∑j,A (x j)=0):
    ∀j,x j∈(jointShortEval A B).ker := by
  intro j
  apply LinearMap.mem_ker.mpr
  by_contra hNZ
  have hn:A (x j)≠0:=by
    intro hz
    apply hNZ
    change (A (x j),B (x j))=0
    rw [hRel,hz,smul_zero]
    rfl
  have he(k:J)(hk:k≠j):A (x k)=0:=by
    by_contra h
    have hQ:jointShortEval A B (x k)≠0:=by
      intro hz
      exact h (congrArg Prod.fst hz)
    exact hk (ht (scalar_joint_restriction_unique_node A B hDim (x k) (x j)
      (t k) (t j) hQ hNZ (hRel k) (hRel j)))
  rw [Finset.sum_eq_single j (fun k _ hk=>he k hk) (by simp)] at hSum
  exact hn hSum

open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem h5_grouped_scalar_line
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    {D:H5RawFrame S.S.r} (R:H5RationalResponseFrame T S.S D)
    (g:h5Response R)
    (hDim:Module.finrank (SourceField K)
      (jointShortEval (h5ShortResponseEval R 0) (h5ShortResponseEval R 1)).range=1)
    (hKer:(jointShortEval (h5ShortResponseEval R 0) (h5ShortResponseEval R 1)).ker=SourceField K∙g):
    ∃ c:Fin S.S.n→SourceField K,∀j,h5GroupedResponse R j=c j • g := by
  have hm:=scalar_group_sum_in_joint_kernel (h5ShortResponseEval R 0) (h5ShortResponseEval R 1)
    hDim S.S.t S.S.ht (h5GroupedResponse R) (h5_grouped_short_relation S R)
    (h5_grouped_lead_sum_zero h S R)
  have he(j:Fin S.S.n):∃c:SourceField K,c • g=h5GroupedResponse R j:=
    Submodule.mem_span_singleton.mp (hKer ▸ hm j)
  choose c hc using he
  exact ⟨c,fun j=>(hc j).symm⟩

set_option pp.fullNames true
#print axioms scalar_group_sum_in_joint_kernel
#print axioms h5_grouped_scalar_line
end M3Integration
