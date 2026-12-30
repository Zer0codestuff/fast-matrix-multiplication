module
public import Tapes.Budgets

/-! Count the rectangles after removing the four assigned boundary strips. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

variable {n d : ℕ} {P : Batch L n} {s : Finset (Fin n)} {S : Finset (Grid n d)} {m : Ends → ℕ}

def area (d : ℕ) (m : Ends → ℕ) := (d+4-width m)*(d+1-height m)

theorem count_allowed {a : ↥s → Ends → ℕ} (h : ∀ g ∈ S, Allows a g) :
    S.card ≤ ∑ l, area d (a l) := by
  let row (l : ↥s) := ({l.val} : Finset (Fin n)) ×ˢ
    Ico (a l (.inl 1)) (d+4-a l (.inl 0)) ×ˢ Ico (a l (.inr 1)) (d+1-a l (.inr 0))
  let addr (g : Grid n d) := (g.1,g.2.1.val,g.2.2.val)
  have he : Set.MapsTo addr S (univ.biUnion row) := by
    intro g hg
    obtain ⟨l,hl,e⟩ := h g hg
    have e₀ := e (.inl 0)
    have e₁ := e (.inl 1)
    have e₂ := e (.inr 0)
    have e₃ := e (.inr 1)
    simp only [cost,ite_true,show (1:Bit) ≠ 0 by decide,ite_false] at e₀ e₁ e₂ e₃
    refine mem_biUnion.mpr ⟨l,mem_univ _,?_⟩
    simp only [row,addr,mem_product,mem_singleton,mem_Ico]
    exact ⟨hl,⟨e₁,by omega⟩,e₃,by omega⟩
  have hi : Function.Injective addr := by
    rintro ⟨l,u,v⟩ ⟨k,i,j⟩ h
    simp [addr,Fin.val_inj] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  refine (card_le_card_of_injOn addr he hi.injOn).trans (card_biUnion_le.trans ?_)
  simp only [row,card_product,card_singleton,one_mul,Nat.card_Ico,Nat.sub_sub,area,width,height]
  exact le_rfl

theorem filled {a : ↥s → Ends → ℕ} (h : ∀ g ∈ S, Allows a g)
    (e : ∑ l, area d (a l) ≤ S.card) {g : Grid n d} (hg : Allows a g) : g ∈ S := by
  have h' : ∀ u ∈ insert g S, Allows a u := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hg
    exact h u hu
  have hc := (count_allowed h').trans e
  by_contra hn
  rw [card_insert_of_notMem hn] at hc
  omega

theorem area_eq (hw : width m ≤ d+4) (hh : height m ≤ d+1) :
    area d m + ((d+1)*width m + (d+4)*height m) =
      (d+4)*(d+1) + width m * height m := by
  have u := Nat.sub_add_cancel hw
  have v := Nat.sub_add_cancel hh
  unfold area
  nlinarith [congrArg (fun x => x * (d+1-height m)) u,
    congrArg (fun x => x * (d+4)) v,congrArg (fun x => x * width m) v]

namespace Budget
variable (b : Budget O P m)

def mixed := ∑ l, width (b.a l) * height (b.a l)
theorem mixed_le : b.mixed ≤ width m * height m := by
  calc
    _ ≤ ∑ l, width (b.a l) * height m :=
      sum_le_sum fun l _ => Nat.mul_le_mul_left _ (b.height_le l)
    _ = _ := by rw [← sum_mul,b.widths]

theorem area_sum (hw : width m ≤ d+4) (hh : height m ≤ d+1) :
    (∑ l, area d (b.a l)) + ((d+1)*width m + (d+4)*height m) =
      (bands O P).card * ((d+4)*(d+1)) + b.mixed := by
  have h := Finset.sum_congr (s₁:=univ) rfl fun l _ =>
    area_eq ((b.width_le l).trans hw) ((b.height_le l).trans hh)
  simp only [sum_add_distrib,← mul_sum,b.widths,b.heights,sum_const,card_univ,
    Fintype.card_coe,smul_eq_mul] at h
  rw [h,mixed]
  ring

theorem force (h : Active O P) (hs : 2*(bands O P).card = n)
    (hm : width m + height m = n) (hn : n ≤ 7) :
    3 * height m ≤ b.mixed := by
  have he := b.area_sum (d:=64) (by omega) (by omega)
  have hl := count_allowed (b.allowed (d:=64) le_rfl)
  have hc := mark_count h (d:=64) le_rfl
  omega

theorem saturated (h : Active O P) (hs : 2*(bands O P).card = n)
    (hm : width m + height m = n) (hw : width m ≤ d+4) (hh : height m ≤ d+1)
    (he : b.mixed = 3 * height m) (hd : d ≤ 64)
    {g : Grid n d} (hg : Allows b.a g) : g ∈ marks (shadow O P d) := by
  apply filled (b.allowed hd) _ hg
  have ha := b.area_sum hw hh
  have hc := mark_count h hd
  rw [he] at ha
  have hq : 2*(∑ l, area d (b.a l)) = n*(d+1)*(d+2) := by
    nlinarith [congrArg (fun x => x*((d+4)*(d+1))) hs,
      congrArg (fun x => x*(d+1)) hm]
  omega

end Budget
end Tapes.Rect
