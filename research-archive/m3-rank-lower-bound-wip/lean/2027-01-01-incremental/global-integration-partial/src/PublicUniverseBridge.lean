import PublicABBridge

/-! Lift the finite index type to the universe of the field without changing
the tape or its length. This avoids imposing same-universe restrictions on
the eventual ordinary AB statement. -/
noncomputable section
namespace M3Integration
open M3Foundation
open scoped BigOperators Matrix
universe u v
variable {K : Type u} [Field K] {I : Type v} [Fintype I]

def sameUniverseIndexEquiv : ULift.{u} (Fin (Fintype.card I)) ≃ I :=
  Equiv.ulift.trans (Fintype.equivFin I).symm

def sameUniverseTape (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) :
    MatrixTape K (Fin 3) (Fin 3) (Fin 3) (ULift.{u} (Fin (Fintype.card I))) :=
  ⟨fun i => T.U (sameUniverseIndexEquiv i),
    fun i => T.V (sameUniverseIndexEquiv i),
    fun i => T.W (sameUniverseIndexEquiv i)⟩

theorem sameUniverseTape_exact
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact) :
    (sameUniverseTape T).BrentExact := by
  classical
  intro p q q' s s' p'
  let f : I → K := fun i => T.U i p q * T.V i q' s * T.W i s' p'
  change (∑ i, f (sameUniverseIndexEquiv i)) = _
  rw [Fintype.sum_equiv sameUniverseIndexEquiv _ f (fun i => rfl)]
  exact h p q q' s s' p'

theorem sameUniverseIndex_card :
    Fintype.card (ULift.{u} (Fin (Fintype.card I))) = Fintype.card I :=
  Fintype.card_congr sameUniverseIndexEquiv

#print axioms sameUniverseTape_exact
#print axioms sameUniverseIndex_card
end M3Integration
