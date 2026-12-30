module
public import Tapes.Words

/-! Passage to the quotient, multiplication by a coordinate and generation in higher degrees. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Module
variable {d : ℕ} [Fintype I] (G : Slices K I J)

abbrev Piece (G : Slices K I J) (d : ℕ) := Raw K I d ⧸ rels G d
def takeQ : Raw K I d →ₗ[K] Piece G d := (rels G d).mkQ
theorem takeQ_zero {v : Raw K I d} : takeQ G v = 0 ↔ Rel G v :=
  Submodule.Quotient.mk_eq_zero _
theorem takeQ_onto (d : ℕ) : Function.Surjective (takeQ (d:=d) G) :=
  Submodule.Quotient.mk_surjective _
def seed (a b : Ax) (i : I) := takeQ G (atom a b i)
def up (x : Ax) : Piece G d →ₗ[K] Piece G (d+1) :=
  (rels G d).mapQ (rels G (d+1)) (tick x) (fun _ hv => Rel.grow x hv)
theorem up_takeQ (x : Ax) (v : Raw K I d) : up G x (takeQ G v) = takeQ G (tick x v) := rfl

theorem up_comm (x y : Ax) (v : Piece G d) :
    up G x (up G y v) = up G y (up G x v) := by
  obtain ⟨v,rfl⟩ := takeQ_onto G _ v
  exact (Submodule.Quotient.eq _).mpr (Rel.swap x y v)
theorem seed_alt (a : Ax) (i : I) : seed G a a i = 0 :=
  (takeQ_zero G).mpr (.alt a i)
theorem seed_skew (a b : Ax) (i : I) : seed G a b i = -seed G b a i := by
  apply eq_neg_of_add_eq_zero_left
  rw [seed,seed,← map_add]
  exact (takeQ_zero G).mpr (.skew _ _ _)
theorem seed_row (b : Ax) (j : J) : ∑ a, ∑ i, G a i j • seed G a b i = 0 := by
  have h := (takeQ_zero G).mpr (.row b j)
  simpa only [rowRel,map_sum,map_smul,seed] using h
theorem seed_point (b : Ax) (i : I) : ∑ a, up G a (seed G a b i) = 0 := by
  have h := (takeQ_zero G).mpr (.point b i)
  simpa only [seed,up_takeQ,map_sum] using h

theorem on_pins {V : Type} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (f : (I → K) →ₗ[K] V)
    (h : ∀ i, f (pin i) ∈ S) (v : I → K) : f v ∈ S := by
  rw [← rebuild v,map_sum]
  exact S.sum_mem fun i _ => by rw [map_smul]; exact S.smul_mem _ (h i)

theorem seeded (S : Submodule K (Piece G 0)) (h : ∀ a b i, seed G a b i ∈ S)
    (v : Piece G 0) : v ∈ S := by
  obtain ⟨v,rfl⟩ := takeQ_onto G _ v
  refine on_pins S _ (fun w => ?_) v
  obtain ⟨a,b,i,rfl⟩ := word_zero w
  exact h a b i

theorem generated (S : Submodule K (Piece G (d+1)))
    (h : ∀ x (v : Piece G d), up G x v ∈ S) (v : Piece G (d+1)) : v ∈ S := by
  obtain ⟨v,rfl⟩ := takeQ_onto G _ v
  refine on_pins S _ (fun w => ?_) v
  obtain ⟨x,u,rfl⟩ := word_succ w
  rw [← tick_pin,← up_takeQ]
  exact h _ _

theorem eliminates {H : Type} (P : Slices K I H) (h : ∀ b j, Rel G (rowRel P b j)) (d : ℕ) :
    rels P d ≤ rels G d := by
  intro v hv
  rw [mem_rels] at *
  induction hv with
  | zero => exact .zero
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | smul c _ ih => exact .smul c ih
  | alt a i => exact .alt _ _
  | skew a b i => exact .skew _ _ _
  | point b i => exact .point _ _
  | row b j => exact h b j
  | grow x _ ih => exact .grow x ih
  | swap x y v => exact .swap _ _ _

theorem all_grow {H : Type} (P : Slices K I H) (S : Space K (Word I (d+1)))
    (h : rels G (d+1) ≤ S) (hx : ∀ x (v : Raw K I d), Rel P v → tick x v ∈ S) :
    rels P (d+1) ≤ S := by
  intro v hv
  rw [mem_rels] at hv
  suffices hi : ∀ {m} (u : Raw K I m), Rel P u →
      ∀ e : m = d+1, (e ▸ u) ∈ S from hi v hv rfl
  intro m u hu
  induction hu with
  | zero => rintro rfl; exact S.zero_mem
  | add _ _ h₁ h₂ => rintro rfl; exact S.add_mem (h₁ rfl) (h₂ rfl)
  | smul c _ ih => rintro rfl; exact S.smul_mem c (ih rfl)
  | point b i => intro e; cases e; exact h (Rel.point _ _)
  | grow x hv _ => intro e; cases e; exact hx x _ hv
  | swap x y v => intro e; cases e; exact h (Rel.swap _ _ _)
  | _ => intro e; cases e

theorem dim_red_quot {P : Slices L I J} {Q : Slices (Red O) I J}
    (h : ∀ a i j, Falls O (P a i j) (Q a i j)) (d : ℕ) :
    finrank L (Piece P d) ≤ finrank (Red O) (Piece Q d) := by
  have e := Submodule.finrank_mono (rels_red h d)
  rw [red_rank] at e
  have p := Submodule.finrank_quotient_add_finrank (rels P d)
  have q := Submodule.finrank_quotient_add_finrank (rels Q d)
  rw [finrank_pi] at p q
  unfold Piece Raw
  omega

end Tapes.Rect
