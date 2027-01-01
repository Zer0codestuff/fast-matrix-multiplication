import FoundationIntegration
import SharpPlane

/-! Native row-capacity specialization from the already certified
column-capacity theorems, by exact reversal and two rotations. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def NativeRowCap (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (d k:Nat):Prop:=
  ∀ H:Submodule K (Fin 3→K),Module.finrank K H=d→∀ G:Finset I,
    (∀ i∈G,∀ p:Fin 3,(fun q=>T.U i p q)∈H)→G.card≤k

theorem exact_native_row_point (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (hT:T.BrentExact) (hi:Fintype.card I≤21) : NativeRowCap T 1 3 := by
  intro H hH G hG
  have hn:H≠⊥ := by intro h;rw [h,finrank_bot] at hH;omega
  obtain ⟨a,ha,ha0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hspan:K∙a=H := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
    rw [finrank_span_singleton ha0,hH]
  apply strong_pointCapacity hT.reverse.rotate.rotate (by decide) (by decide) (by decide) hi a ha0 G
  intro i hiG q
  change (fun p=>T.U i q p)∈K∙a
  rw [hspan]
  exact hG i hiG q

theorem exact_native_row_plane (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (hT:T.BrentExact) (hi:Fintype.card I≤21) : NativeRowCap T 2 8 := by
  intro H hH G hG
  apply sharp_plane8 hT.reverse.rotate.rotate (by decide) (by decide) (by decide) hi H hH G
  intro i hiG q
  change (fun p=>T.U i q p)∈H
  exact hG i hiG q

set_option pp.fullNames true
#print axioms exact_native_row_point
#print axioms exact_native_row_plane
end M3Integration
