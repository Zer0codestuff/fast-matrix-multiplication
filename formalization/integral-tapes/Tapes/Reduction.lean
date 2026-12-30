module
public import Tapes.Places

/-! Reduction of a subspace by pivot elimination. No finite generation of valuation ideals is used. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Module
abbrev Space (K I : Type) [Field K] := Submodule K (I → K)
def Links (O : ValuationSubring L) (x : I → L) (a : I → Red O) :=
  ∀ i, Falls O (x i) (a i)

namespace Links
variable {x y : I → L} {a b : I → Red O}
theorem unique (h : Links O x a) (g : Links O x b) : a = b :=
  funext fun i => (h i).unique (g i)
theorem zero : Links O (0 : I → L) 0 := fun _ => Falls.zero
theorem single (i : I) : Links O (Pi.single i (1:L)) (Pi.single i 1) := by
  intro j
  simp only [Pi.single_apply]
  split <;> first | exact Falls.one | exact Falls.zero
theorem add (h : Links O x a) (g : Links O y b) : Links O (x+y) (a+b) :=
  fun i => (h i).add (g i)
theorem sub (h : Links O x a) (g : Links O y b) : Links O (x-y) (a-b) :=
  fun i => (h i).sub (g i)
theorem neg (h : Links O x a) : Links O (-x) (-a) :=
  fun i => (h i).neg
theorem smul {u : L} {v : Red O} (h : Links O x a) (c : Falls O u v) :
    Links O (u • x) (v • a) := fun i => c.mul (h i)
theorem sum (s : Finset J) {x : J → I → L} {a : J → I → Red O}
    (h : ∀ j ∈ s, Links O (x j) (a j)) : Links O (∑ j ∈ s, x j) (∑ j ∈ s, a j) := by
  intro i
  rw [Finset.sum_apply,Finset.sum_apply]
  exact Falls.sum s fun j hj => h j hj i
end Links

def red (O : ValuationSubring L) (S : Space L I) : Space (Red O) I where
  carrier := {a | ∃ x ∈ S, Links O x a}
  zero_mem' := ⟨0,S.zero_mem,Links.zero⟩
  add_mem' := by
    rintro a b ⟨x,hx,e⟩ ⟨y,hy,f⟩
    exact ⟨_,S.add_mem hx hy,e.add f⟩
  smul_mem' := by
    rintro c a ⟨x,hx,e⟩
    obtain ⟨u,h⟩ := Falls.lift c
    exact ⟨_,S.smul_mem u hx,e.smul h⟩

theorem red_mono {P Q : Space L I} (h : P ≤ Q) : red O P ≤ red O Q := by
  rintro a ⟨x,hx,e⟩
  exact ⟨x,h hx,e⟩

def cut (S : Space K I) (i : I) : Space K I :=
  S ⊓ LinearMap.ker (LinearMap.proj i)
theorem mem_cut {S : Space K I} {x : I → K} {i : I} :
    x ∈ cut S i ↔ x ∈ S ∧ x i = 0 := Iff.rfl

theorem cut_rank [Fintype I] {S : Space K I} {x : I → K} (h : x ∈ S) {i : I}
    (hi : x i = 1) : finrank K S = finrank K (cut S i) + 1 := by
  have he : cut S i ⊔ K ∙ x = S := by
    apply le_antisymm (sup_le inf_le_left (Submodule.span_le.mpr (by simpa)))
    intro y hy
    refine Submodule.mem_sup.mpr ⟨y - (y i) • x, ?_, (y i) • x,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x), sub_add_cancel _ _⟩
    exact mem_cut.mpr ⟨S.sub_mem hy (S.smul_mem _ h),by simp [hi]⟩
  have hn : x ∉ cut S i := fun e => one_ne_zero (hi.symm.trans (mem_cut.mp e).2)
  exact (congrArg (fun U : Space K I => finrank K U) he.symm).trans
    (Submodule.finrank_sup_span_singleton hn)

theorem cut_red {S : Space L I} {x : I → L} {a : I → Red O} (h : x ∈ S)
    (e : Links O x a) {i : I} (hi : x i = 1) :
    red O (cut S i) = cut (red O S) i := by
  apply le_antisymm
  · rintro b ⟨y,⟨hy,hz⟩,ey⟩
    have H : y i = 0 := hz
    exact mem_cut.mpr ⟨⟨y,hy,ey⟩,(ey i).unique (by rw [H]; exact Falls.zero)⟩
  intro b hb
  obtain ⟨⟨y,hy,ey⟩,hz⟩ := mem_cut.mp hb
  refine ⟨y - y i • x, mem_cut.mpr ⟨S.sub_mem hy (S.smul_mem _ h), by simp [hi]⟩,?_⟩
  simpa only [hz,zero_smul,sub_zero] using ey.sub (e.smul (ey i))

theorem red_rank (O : ValuationSubring L) [Fintype I] (S : Space L I) :
    finrank (Red O) (red O S) = finrank L S := by
  by_cases h : S = ⊥
  · have hb : red O S = ⊥ := by
      rw [eq_bot_iff]
      rintro a ⟨x,hx,e⟩
      rw [h,Submodule.mem_bot] at hx
      rw [hx] at e
      rw [Submodule.mem_bot]; exact e.unique Links.zero
    rw [hb,h]
    simp
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i,a,hi,ha,e⟩ := Falls.normalize O x hn
  have hw : (fun j => x j / x i) ∈ S := by
    simpa only [Pi.smul_def,smul_eq_mul,div_eq_inv_mul] using S.smul_mem (x i)⁻¹ hx
  have har : a ∈ red O S := ⟨_,hw,e⟩
  have hr := cut_rank hw (i:=i) (div_self hi)
  have he := cut_red hw e (i:=i) (div_self hi)
  rw [cut_rank har ha, ← he, red_rank O (cut S i), hr]
termination_by finrank L S
decreasing_by omega

end Tapes.Rect
