module
public import Tapes.Slots

/-! Choose lifts compatibly along one incoming edge at every ordinary grid point. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Shape Module
variable {n d : ℕ} {P : Batch L n} {D : Shape n}

structure Limit (O : ValuationSubring L) (P : Batch L n) (D : Shape n) : Prop where
  fixed : Fixed O P
  pattern : Pattern O P D
  clean : ∀ {d : ℕ}, d ≤ 64 → red O (rels P.total d) = (grid (Red O) n d).ker

structure Entry (O : ValuationSubring L) (P : Batch L n) (g : Grid n d) where
  x : Raw L (Lane n) d
  y : Raw (Red O) (Lane n) d
  rel : Rel P.cols x
  link : Links O x y
  value : grid (Red O) n d y = pin g

def Limit.entry (H : Limit O P D) (hl : 2 ≤ d) (hu : d ≤ 64) (i : D.Slots d) :
    Entry O P (D.cell i) := by
  have he := marked_lift H.fixed.left.1 ((H.pattern hl hu _).mpr (D.cell_mem i))
  exact ⟨he.choose,rep _ _,he.choose_spec.1,he.choose_spec.2,grid_rep _⟩

def Entry.shifted {g : Grid n d} {u : Grid n (d+1)} (a : Entry O P g) (r : Ax)
    (e : nextGrid r g = u) : Entry O P u where
  x := jump r a.x
  y := jump r a.y
  rel := Rel.smul _ (.grow _ a.rel)
  link := a.link.jump r
  value := by rw [grid_jump,a.value,shift_pin,e]

structure Table (O : ValuationSubring L) (P : Batch L n) (D : Shape n) (d : ℕ) where
  limit : Limit O P D
  lower : 2 ≤ d
  upper : d ≤ 64
  data : ∀ i : D.Slots d, Entry O P (D.cell i)

def Limit.start (H : Limit O P D) : Table O P D 2 :=
  ⟨H,le_rfl,by decide,H.entry le_rfl (by decide)⟩

namespace Table
variable (T : Table O P D d)
def grow (hu : d+1 ≤ 64) : Table O P D (d+1) where
  limit := T.limit
  lower := T.lower.trans (Nat.le_succ _)
  upper := hu
  data i := match i with
    | .inl u => (T.data (.inl (u.1,previous u.2))).shifted (letter u.2)
        (by simp only [cell,nextGrid,advance_prev])
    | .inr v => T.limit.entry (T.lower.trans (Nat.le_succ _)) hu (.inr v)

def vec (i : D.Slots d) := takeQ P.total (T.data i).x
def combine := send (K:=L) T.vec
theorem combine_pin (i : D.Slots d) : T.combine (pin i) = T.vec i := send_pin _ _

theorem chosen (hu : d+1 ≤ 64) (l : ↥D.good) (u : Box (d+3) d) (x : Ax)
    (h : Rows.Chosen u.1.val u.2.val x) :
    step P.total x (T.vec (.inl (l,u))) =
      (T.grow hu).vec (D.advance x (.inl (l,u))) := by
  obtain ⟨hx,he⟩ := picked u x h
  change step P.total x (takeQ P.total (T.data (.inl (l,u))).x) =
    takeQ P.total (jump (letter (nextBox x u))
      (T.data (.inl (l,previous (nextBox x u)))).x)
  rw [hx,he,step_takeQ]

theorem combine_eq (a : D.Slots d → L) :
    T.combine a = takeQ P.total (send (fun i => (T.data i).x) a) := by
  simp only [combine,vec,send_apply,map_sum,map_smul]

theorem reduce_eq (a : D.Slots d → Red O) (i : D.Slots d) :
    grid (Red O) n d (send (fun j => (T.data j).y) a) (D.cell i) = a i := by
  simp only [send_apply,map_sum,map_smul,Entry.value,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,pin_at,D.cell_injective.eq_iff,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_univ,ite_true]

include T in
theorem reduction_zero {x : Raw L (Lane n) d} {y : Raw (Red O) (Lane n) d}
    (hx : takeQ P.total x = 0) (hy : Links O x y) :
    grid (Red O) n d y = 0 := by
  have h : y ∈ red O (rels P.total d) := ⟨x,(takeQ_zero P.total).mp hx,hy⟩
  rw [T.limit.clean T.upper] at h
  exact h

end Table
end Tapes.Rect
