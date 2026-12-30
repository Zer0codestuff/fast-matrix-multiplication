module
public import Tapes.Areas

/-! The only possible grid pattern has two complete bands and a third starting in degree three. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

variable {n d : ℕ} {P : Batch L n} {m : Ends → ℕ}

theorem two_constraints {a b k : ℕ} (h : a+b = n) (hl : 1 ≤ n) (hu : n ≤ 7)
    (he : 2*k = n) (ha : 3*b ≤ a*b) (hb : 3*a ≤ b*a) :
    n = 6 ∧ a = 3 ∧ b = 3 := by
  have ea : a ≠ 0 := by intro e; rw [e,zero_mul] at ha; omega
  have eb : b ≠ 0 := by intro e; rw [e,zero_mul] at hb; omega
  have h₁ := Nat.le_of_mul_le_mul_right ha (Nat.pos_of_ne_zero eb)
  have h₂ := Nat.le_of_mul_le_mul_right hb (Nat.pos_of_ne_zero ea)
  omega

theorem single_support [Fintype I] (x : I → ℕ) {l : I} (hx : ∑ i, x i = x l) :
    ∀ i, i ≠ l → x i = 0 := by
  have h : ∑ i, (if l = i then x l else 0) = ∑ i, x i := by simp [hx]
  have e := (sum_eq_sum_iff_of_le (s:=univ) (f:=fun i => if l = i then x l else 0)
    (g:=x) (by intro i _; split <;> simp_all only [le_refl,Nat.zero_le])).mp h
  intro i hi
  simpa only [ite_eq_right (Ne.symm hi)] using (e i (mem_univ i)).symm

theorem Budget.concentrated (b : Budget O P m) (hw : width m = 3)
    (hh : height m = 3) (hm : b.mixed = 9) :
    ∃ l, width (b.a l) = 3 ∧ height (b.a l) = 3 ∧ ∀ j, j ≠ l → b.a j = 0 := by
  have hc : ∃ l, width (b.a l) ≠ 0 := by
    by_contra! h
    have e := b.widths
    simp [h,hw] at e
  obtain ⟨l,hl⟩ := hc
  have he : b.mixed = ∑ j, width (b.a j)*height m := by
    rw [← sum_mul,b.widths,hw,hh,hm]
    rfl
  have hq := (sum_eq_sum_iff_of_le (s:=univ) (fun j _ =>
    Nat.mul_le_mul_left (width (b.a j)) (b.height_le j))).mp he
  have hlh := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl) (hq l (mem_univ _))
  have hz := single_support (fun j => height (b.a j)) (b.heights.trans hlh.symm)
  have hlw : width (b.a l) = 3 := by
    unfold mixed at hm
    rw [sum_eq_single_of_mem l (mem_univ _) (fun j _ h => by rw [hz j h,mul_zero]),hlh,hh] at hm
    omega
  have hwz := single_support (fun j => width (b.a j)) (b.widths.trans (hw.trans hlw.symm))
  refine ⟨l,hlw,hlh.trans hh,?_⟩
  intro j hj
  have hwj := hwz j hj
  have hhj := hz j hj
  unfold width at hwj
  unfold height at hhj
  ext i
  rw [Pi.zero_apply]
  rcases i with i|i <;> rcases bits i with rfl|rfl <;> omega

structure Shape (n : ℕ) where
  good : Finset (Fin n)
  bad : Fin n
  apart : bad ∉ good
  a : Fin 4
  b : Fin 4

def Shape.contains (D : Shape n) (g : Grid n d) : Prop :=
  g.1 ∈ D.good ∨ (g.1 = D.bad ∧ D.a.val ≤ g.2.1.val ∧ g.2.1.val ≤ D.a.val + d ∧
    D.b.val ≤ g.2.2.val ∧ g.2.2.val + 3 ≤ D.b.val + d)

def Pattern (O : ValuationSubring L) (P : Batch L n) (D : Shape n) :=
  ∀ {d : ℕ}, 2 ≤ d → d ≤ 64 → ∀ g : Grid n d, g ∈ marks (shadow O P d) ↔ D.contains g

theorem Budget.pattern (b : Budget O P m) (h : Active O P) (hs : 2*(bands O P).card = n)
    (hn : n = 6) (hw : width m = 3) (hh : height m = 3) (hm : b.mixed = 9) :
    ∃ D, Pattern O P D := by
  obtain ⟨l,hl,hr,hz⟩ := b.concentrated hw hh hm
  unfold width at hl
  unfold height at hr
  let D : Shape n := ⟨(bands O P).erase l.val,l.val,notMem_erase _ _,
    ⟨b.a l (.inl 1),by omega⟩,⟨b.a l (.inr 1),by omega⟩⟩
  refine ⟨D,?_⟩
  intro d h₂ hd g
  have he : (∀ i, b.a l i ≤ cost g i) ↔
      (D.a.val ≤ g.2.1.val ∧ g.2.1.val ≤ D.a.val + d ∧
       D.b.val ≤ g.2.2.val ∧ g.2.2.val + 3 ≤ D.b.val + d) := by
    simp only [D]
    constructor
    · intro t
      have u := t (.inl 0)
      have v := t (.inl 1)
      have w := t (.inr 0)
      have z := t (.inr 1)
      simp only [cost,ite_true,show (1:Bit) ≠ 0 by decide,ite_false] at u v w z
      omega
    intro t i
    rcases i with i|i <;> rcases bits i with rfl|rfl <;>
      simp only [cost,ite_true,show (1:Bit) ≠ 0 by decide,ite_false] <;> omega
  constructor
  · intro hg
    obtain ⟨j,ej,hj⟩ := b.allowed hd g hg
    by_cases h : j = l
    · subst j; exact Or.inr ⟨ej,he.mp hj⟩
    exact Or.inl (mem_erase.mpr ⟨by rw [ej]; exact fun u => h (Subtype.ext u),ej.symm ▸ j.property⟩)
  intro hg
  refine b.saturated h hs (by omega) (by omega) (by omega) (by omega) hd ?_
  rcases hg with h|⟨h,h'⟩
  · obtain ⟨ne,mem⟩ := mem_erase.mp h
    let j : ↥(bands O P) := ⟨g.1,mem⟩
    have hj : j ≠ l := fun e => ne (congrArg Subtype.val e)
    exact ⟨j,rfl,by rw [hz j hj]; exact fun _ => Nat.zero_le _⟩
  exact ⟨l,h,he.mpr h'⟩

theorem exceptional [Infinite L] [Infinite (Red O)] (H : Fixed O P) (hl : 1 ≤ n) (hu : n ≤ 7) :
    n = 6 ∧ ∃ D, Pattern O P D := by
  obtain ⟨p,A,⟨N⟩⟩ := useful H
  have b := balance N H hu
  obtain ⟨f,h⟩ := common N H b
  obtain ⟨m,hm,hlf,hrf⟩ := h.budgets
  obtain ⟨l⟩ := distribute_all H.left.1 hlf
  obtain ⟨r⟩ := distribute_all H.right.1 hrf
  have ha := (wh m).trans hm
  have he := l.force H.left b.left ha hu
  have hr := (r.force H.right b.right (by rw [width_cross,height_cross,add_comm,ha]) hu).trans
    r.mixed_le
  obtain ⟨hn,hw,hh⟩ := two_constraints ha hl hu b.left (he.trans l.mixed_le) hr
  have hle := l.mixed_le
  rw [hw,hh] at hle
  exact ⟨hn,l.pattern H.left b.left hn hw hh (by omega)⟩
end Tapes.Rect
