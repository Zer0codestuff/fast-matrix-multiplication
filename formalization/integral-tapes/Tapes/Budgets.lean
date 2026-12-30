module
public import Tapes.Multiplicity

/-! Distribute each root multiplicity among bands and propagate all four constraints down in degree. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

variable {n d : ℕ} {P : Batch L n} {s : Finset (Fin n)} {S : Finset (Grid n d)} {m : Ends → ℕ}

theorem allocate [Fintype I] (v : I → ℕ) {k : ℕ} (h : k ≤ ∑ i, v i) :
    ∃ a : I → ℕ, (∑ i, a i) = k ∧ ∀ i, a i ≤ v i := by
  induction k with
  | zero => exact ⟨0,by simp,fun _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨a,ha,he⟩ := ih (by omega)
    have hex : ∃ i, a i < v i := by
      by_contra! e
      have hl := sum_le_sum (s:=univ) (fun i _ => e i)
      omega
    obtain ⟨i,hi⟩ := hex
    refine ⟨fun j => a j + if i = j then 1 else 0,?_,?_⟩
    · simp [sum_add_distrib,ha]
    intro j
    dsimp only
    split
    · next eq => subst j; exact hi
    simpa using he j

theorem Fits.distribute (h : Fits S m) :
    ∃ a : ↥(S.image Prod.fst) → Ends → ℕ, (∀ i, ∑ l, a l i = m i) ∧
      ∀ l g, g ∈ S → g.1 = l.val → ∀ i, a l i ≤ cost g i := by
  let s := S.image Prod.fst
  have arb (i : Ends) (l : ↥s) :
      ∃ g ∈ S, g.1 = l.val ∧ ∀ u ∈ S, u.1 = l.val → cost g i ≤ cost u i := by
    obtain ⟨u,hu,he⟩ := mem_image.mp l.property
    let T := S.filter fun g => g.1 = l.val
    obtain ⟨g,hg,hc⟩ := T.exists_min_image (fun u => cost u i) ⟨u,mem_filter.mpr ⟨hu,he⟩⟩
    exact ⟨g,(mem_filter.mp hg).1,(mem_filter.mp hg).2,fun x hx ex =>
      hc x (mem_filter.mpr ⟨hx,ex⟩)⟩
  choose g hg he hc using arb
  let w (i : Ends) : Pick s S := ⟨g i,he i,hg i⟩
  choose a ha hb using fun i => allocate (fun l => cost (g i l) i) (h (w i) i)
  exact ⟨fun l i => a i l,ha,fun l u hu eu i => (hb i l).trans (hc i l u hu eu)⟩

theorem stay (g : Grid n d) (i : Ends) : ∃ x : Ax, cost (nextGrid x g) i = cost g i := by
  rcases i with i|i
  · rcases bits i with rfl|rfl
    · exact ⟨(1,0),by simp [cost,nextGrid,nextBox]⟩
    exact ⟨(0,0),rfl⟩
  rcases bits i with rfl|rfl
  · exact ⟨(0,1),by simp [cost,nextGrid,nextBox]⟩
  exact ⟨(0,0),rfl⟩

theorem reaches (h : Batch.Approaches O P) {g : Grid n d} (hg : g ∈ marks (shadow O P d))
    (i : Ends) {k : ℕ} (hk : d ≤ k) :
    ∃ u ∈ marks (shadow O P k), u.1 = g.1 ∧ cost u i = cost g i := by
  induction hk with
  | refl => exact ⟨g,hg,rfl,rfl⟩
  | step _ ih =>
    obtain ⟨u,hu,he,hc⟩ := ih
    obtain ⟨x,hx⟩ := stay u i
    exact ⟨nextGrid x u,marked_next h hu x,he,hx.trans hc⟩

def Allows (a : ↥s → Ends → ℕ) (g : Grid n d) :=
  ∃ l : ↥s, g.1 = l.val ∧ ∀ i, a l i ≤ cost g i

structure Budget (O : ValuationSubring L) (P : Batch L n) (m : Ends → ℕ) where
  a : ↥(bands O P) → Ends → ℕ
  total : ∀ i, ∑ l, a l i = m i
  allowed : ∀ {d : ℕ}, d ≤ 64 → ∀ g ∈ marks (shadow O P d), Allows a g

theorem distribute_all (h : Batch.Approaches O P) (e : Fits (marks (shadow O P 64)) m) :
    Nonempty (Budget O P m) := by
  obtain ⟨a,ha,he⟩ := e.distribute
  refine ⟨a,ha,?_⟩
  intro d hd g hg
  obtain ⟨v,hv,ev,_⟩ := reaches h hg (.inl 0) hd
  let l : ↥(bands O P) := ⟨g.1,mem_image.mpr ⟨v,hv,ev⟩⟩
  refine ⟨l,rfl,fun i => ?_⟩
  obtain ⟨u,hu,eu,cu⟩ := reaches h hg i hd
  rw [← cu]
  exact he l u hu eu i

def width (m : Ends → ℕ) := m (.inl 0) + m (.inl 1)
def height (m : Ends → ℕ) := m (.inr 0) + m (.inr 1)
theorem wh (m : Ends → ℕ) : width m + height m = ∑ i, m i := by
  rw [Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_two]
  rfl
theorem width_cross (m : Ends → ℕ) : width (m ∘ cross) = height m := rfl
theorem height_cross (m : Ends → ℕ) : height (m ∘ cross) = width m := rfl

namespace Budget
variable (b : Budget O P m)
theorem widths : ∑ l, width (b.a l) = width m := by
  simp only [width,sum_add_distrib,b.total]
theorem heights : ∑ l, height (b.a l) = height m := by
  simp only [height,sum_add_distrib,b.total]
theorem width_le (l : ↥(bands O P)) : width (b.a l) ≤ width m :=
  b.widths ▸ single_le_sum (f:=fun i => width (b.a i)) (fun _ _ => Nat.zero_le _) (mem_univ l)
theorem height_le (l : ↥(bands O P)) : height (b.a l) ≤ height m :=
  b.heights ▸ single_le_sum (f:=fun i => height (b.a i)) (fun _ _ => Nat.zero_le _) (mem_univ l)
end Budget
end Tapes.Rect
