module
public import Tapes.Torus

/-! A simultaneous fixed point through degree 64 from a hypothetical border decomposition. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Filter Module Tapes.Laurent
variable {n d : ℕ}

def labels (n : ℕ) : Weight n := ⟨1,100,fun h => h.val*10000⟩
theorem label_inj (hd : d ≤ 64) :
    Function.Injective ((labels n).key (d:=d)) ∧
    Function.Injective ((labels n).flip.key (d:=d)) := by
  constructor <;> rintro ⟨h,i,j⟩ ⟨k,p,q⟩ he <;>
    simp only [Weight.key,labels,Weight.flip] at he <;>
    apply Prod.ext <;> first | (apply Fin.ext; dsimp; omega) | (apply Prod.ext <;> apply Fin.ext <;>
      dsimp <;> omega)

def Active (O : ValuationSubring L) (P : Batch L n) : Prop :=
  Batch.Approaches O P ∧ Large P.cols ∧ ∀ d ≤ 64, Split (shadow O P d)

structure Fixed (O : ValuationSubring L) (P : Batch L n) : Prop where
  left : Active O P
  right : Active O P.flip
  nonzero : ∀ x t, P.a x t ≠ 0
  small : ∃ x, x ≠ 0 ∧ Falls O x 0

theorem Fixed.flip {P : Batch L n} (h : Fixed O P) : Fixed O P.flip :=
  ⟨h.right,h.left,fun x t => h.nonzero x.swap t,h.small⟩

theorem active_change [IsAlgClosed L] {P : Batch L n} {w : Weight n}
    (h : Batch.Approaches O P) (hl : Large P.cols)
    (hw : ∀ d ≤ 64, Function.Injective (w.key (d:=d))) :
    ∀ᶠ δ in slow O, Active O (w.change δ P) := by
  have e : ∀ᶠ δ in slow O, ∀ d : Fin 65, Split (shadow O (w.change δ P) d.val) :=
    eventually_all.mpr fun d => w.splits h (hw d (by omega))
  filter_upwards [e,w.approaches h,slow_small O] with δ H ha hd
  refine ⟨ha,fun d => ?_,fun d h' => H ⟨d,by omega⟩⟩
  rw [w.piece_eq δ P hd.1]
  exact hl d

theorem nontrivial_place (K : Type) [Field K] (hn : 1 ≤ n)
    (O : ValuationSubring (Ambient K n)) (h : Batch.Approaches O (generic K n)) :
    ∃ x, x ≠ 0 ∧ Falls O x 0 := by
  let i : Lane n := (0,⟨0,hn⟩)
  let a : Ax := (1,1)
  let t : Terms n := (0,i.2)
  let v : Inputs n → K := fun u => if u.1 = finProdFinEquiv t then 1 else 0
  obtain ⟨U,f,F⟩ := free_place v
  have H : Falls U ((generic K n).total a i i) 1 := by
    rw [Batch.total_apply]
    have eq : ∑ j : Terms n, (if j = t then (1:Red U) else 0) = 1 := by simp
    rw [← eq]
    refine Falls.sum _ fun j _ => ?_
    have e := ((F (finProdFinEquiv j,.inr (.inr a))).mul
      (F (finProdFinEquiv j,.inl i))).mul (F (finProdFinEquiv j,.inr (.inl i.swap)))
    change Falls U ((generic K n).a a j * (generic K n).b i j * (generic K n).c i j) _ at e
    by_cases hj : j = t <;> simpa [v,hj] using e
  refine ⟨_,H.ne one_ne_zero,?_⟩
  simpa [target,a,i] using h a i i

theorem fixed_point (K : Type) [Field K] (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 7)
    (h : borderLE (3*n) (mm K n false)) :
    ∃ (O : ValuationSubring (Ambient K n)) (_ : K →+* Red O) (P : Batch (Ambient K n) n),
      Fixed O P := by
  obtain ⟨O,f,he⟩ := generic_place K n hn hu h
  obtain ⟨x,hx,e⟩ := nontrivial_place K hn O he
  obtain ⟨a,b⟩ := generic_large K n
  have ha := active_change (w:=labels n) he a (fun _ hd => (label_inj hd).1)
  have hb := active_change (w:=(labels n).flip) he.flip b (fun _ hd => (label_inj hd).2)
  obtain ⟨δ,⟨u,v⟩,hd,_⟩ := slow_pick e hx ((ha.and hb).and (slow_small O))
  refine ⟨O,f,(labels n).change δ (generic K n),u,?_,?_,x,hx,e⟩
  · rw [Weight.flip_change]; exact v
  exact fun a t => mul_ne_zero (zpow_ne_zero _ hd) (generic_ne _ a t)

theorem marked_lift {P : Batch L n} (h : Batch.Approaches O P)
    {g : Grid n d} (hg : g ∈ marks (shadow O P d)) :
    ∃ v, Rel P.cols v ∧ Links O v (rep (Red O) g) :=
  lifted h (v:=rep _ g) (by rw [grid_rep]; exact marked.mp hg)

theorem marked_next {P : Batch L n} (h : Batch.Approaches O P)
    {g : Grid n d} (hg : g ∈ marks (shadow O P d)) (x : Ax) :
    nextGrid x g ∈ marks (shadow O P (d+1)) := by
  obtain ⟨v,hv,he⟩ := marked_lift h hg
  exact marked.mpr ⟨jump x (rep (Red O) g), ⟨jump x v,Rel.smul _ (.grow _ hv), he.jump x⟩,
    by rw [grid_jump,grid_rep,shift_pin]⟩

theorem mark_count {P : Batch L n} (h : Active O P) (hd : d ≤ 64) :
    n*(d+1)*(d+2) ≤ 2*(marks (shadow O P d)).card := by
  rw [marks_eq (h.2.2 d hd)]
  exact many h.1 h.2.1 d
end Tapes.Rect
