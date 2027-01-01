import H4NativeProjectedMoments
import SymbolicLowGroupCapacity

/-! Ten-node aligned projected banks have a common nonzero vector
moment direction. A singleton passive high group with a fixed
literal V row reflects that direction to its literal inner column. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

 theorem singleton_alignedGroupRow {n:Nat} {F:Type*} [Field F]
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (f:Fin 3→F) (B:(Fin 3→F)≃ₗ[F](Fin 3→F)) (g:I→Fin n) (w sigma:I→F) (j:Fin n) (i:I)
    (hG:activeGroup g w j={i}):
    alignedGroupRow T f B g w sigma j=(w i*sigma i) • B ((T.V i).transpose.mulVec f) := by
  have hi:i∈activeGroup g w j:=by rw [hG];exact Finset.mem_singleton_self _
  have hgi:g i=j:=((activeGroup_mem g w j i).mp hi).1
  unfold alignedGroupRow
  apply Finset.sum_eq_single i
  · intro k hk hki
    have hgk:g k=j:=(Finset.mem_filter.mp hk).2
    have hw:w k=0:=by
      by_contra hn
      have hkm:= (activeGroup_mem g w j k).mpr ⟨hgk,hn⟩
      rw [hG] at hkm
      exact hki (Finset.mem_singleton.mp hkm)
    rw [hw,zero_mul,zero_smul]
  · intro hn
    exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgi⟩))

set_option pp.fullNames true
#print axioms singleton_alignedGroupRow
end M3Integration
