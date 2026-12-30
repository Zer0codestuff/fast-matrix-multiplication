module
public import Tapes.Spanning

/-! Lift multiplication to coordinates in the three consecutive bases. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Shape
variable {n d : ℕ} {P : Batch L n} {D : Shape n}

structure Transfer (T : Table O P D d) (U : Table O P D (d+1)) where
  M : Ax → D.Slots d → D.Slots (d+1) → L
  action : ∀ x i, U.combine (M x i) = step P.total x (T.vec i)
  chosen : ∀ x (l : ↥D.good) (u : Box (d+3) d), Rows.Chosen u.1.val u.2.val x →
    M x (.inl (l,u)) = pin (D.advance x (.inl (l,u)))

def Table.transfer (T : Table O P D d) (hu : d+1 ≤ 64) :
    Transfer T (T.grow hu) := by
  have E (x : Ax) (i : D.Slots d) :
      ∃ a, (T.grow hu).combine a = step P.total x (T.vec i) := by
    rw [Table.vec,step_takeQ]
    exact (T.grow hu).expand (.smul _ (.grow _ (T.data i).rel))
  choose M h using E
  refine ⟨M,h,?_⟩
  intro x l u he
  apply (T.grow hu).independent
  rw [h,Table.combine_pin,T.chosen hu l u x he]

namespace Transfer
variable {T : Table O P D d} {U : Table O P D (d+1)}
    {V : Table O P D (d+2)} (A : Transfer T U) (B : Transfer U V)

theorem reduces (x : Ax) (i : D.Slots d) : Links O (A.M x i) (pin (D.advance x i)) := by
  have e := A.action x i
  rw [Table.vec,step_takeQ] at e
  apply U.coord e ((T.data i).link.jump x)
  rw [grid_jump,(T.data i).value,shift_pin,D.advance_cell]

theorem act (x : Ax) (a : D.Slots d → L) :
    U.combine (send (A.M x) a) = step P.total x (T.combine a) := by
  rw [send_apply,map_sum]
  simp only [map_smul,A.action]
  rw [Table.combine,send_apply,map_sum]
  simp only [map_smul]

theorem square (x y : Ax) (u : D.Slots d) :
    send (B.M x) (A.M y u) = send (B.M y) (A.M x u) := by
  apply V.independent
  rw [B.act,B.act,A.action,A.action,step_comm]

theorem forced {T : Table O P D 2} {U : Table O P D 3} (F : Transfer T U) :
    ∃ (i : D.Main 2) (x : Ax) (v : Extra 3), F.M x (.inl i) (.inr v) ≠ 0 := by
  by_contra! h
  let v : D.Slots 3 := .inr (0,0)
  let W := (LinearMap.ker (LinearMap.proj (R:=L) (φ:=fun _ : D.Slots 3 => L) v)).map U.combine
  have hx (x : Ax) (a : D.Slots 2 → L) : step P.total x (T.combine a) ∈ W := by
    rw [← F.act,send_apply,map_sum]
    refine W.sum_mem fun i _ => ?_
    rw [map_smul]
    apply W.smul_mem
    rcases i with i|i
    · exact ⟨_,LinearMap.mem_ker.mpr (h i x (0,0)),rfl⟩
    exact Fin.elim0 i.2
  have hg : rels P.cols 3 ≤ W.comap (takeQ P.total) := by
    apply all_grow (d:=2) P.total P.cols
    · intro z hz
      rw [Submodule.mem_comap,(takeQ_zero P.total).mpr hz]
      exact W.zero_mem
    intro x z hz
    obtain ⟨a,ha⟩ := T.expand hz
    rw [Submodule.mem_comap,← up_takeQ,← ha,← step_turn]
    exact W.smul_mem _ (hx _ _)
  have he : U.vec v ∈ W := hg (U.data v).rel
  obtain ⟨a,ha,he⟩ := he
  have eq := U.independent (he.trans (U.combine_pin v).symm)
  have ev : a v = 0 := ha
  rw [eq,pin_at,ite_eq_left rfl] at ev
  exact one_ne_zero ev
end Transfer
end Tapes.Rect
