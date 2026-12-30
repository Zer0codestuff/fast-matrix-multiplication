module
public import Tapes.Widths
public import Mathlib.Data.Fintype.Basic

/-! All ordered joins, including both replacement corners. -/
@[expose] public section
namespace Tapes.Laurent

def bank (extra : Tape) (i : Fin 4) :=
  match i.val with
  | 0 => corner1
  | 1 => corner2
  | 2 => corner3
  | _ => extra

def joins (extra : Tape) : Prop :=
  ∀ i j : Fin 4, valid (join (i.val+1) (bank extra i) (bank extra j))
    (i.val+j.val+1) false = true

instance (extra : Tape) : Decidable (joins extra) := by unfold joins; infer_instance

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem allJoins : joins corner4 ∧ joins sparse ∧ joins termwise := by decide +kernel

end Tapes.Laurent
