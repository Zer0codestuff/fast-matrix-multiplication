module
public import Tapes.Grid

/-! Dimensions of specialized images, pivot positions and coordinate subspaces. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Module
variable {n d : ℕ} [Fintype I]

def shadow (O : ValuationSubring L) (P : Batch L n) (d : ℕ) :=
  Submodule.map (grid (Red O) n d) (red O (rels P.cols d))

theorem lifted {P : Batch L n} (h : Batch.Approaches O P)
    {v : Raw (Red O) (Lane n) d} (hv : grid (Red O) n d v ∈ shadow O P d) :
    v ∈ red O (rels P.cols d) := by
  obtain ⟨w,hw,he⟩ := hv
  have hk : v - w ∈ LinearMap.ker (grid (Red O) n d) := by
    rw [LinearMap.mem_ker,map_sub,he,sub_self]
  simpa only [sub_add_cancel] using Submodule.add_mem _ (Batch.initial h _ (grid_kernel _ _ _ hk)) hw

theorem image_rank {V : Type} [AddCommGroup V] [Module K V]
    (f : (I → K) →ₗ[K] V) (S : Space K I)
    (h : LinearMap.ker f ≤ S) :
    finrank K (S.map f) + finrank K (LinearMap.ker f) = finrank K S := by
  have e := (f.domRestrict S).finrank_range_add_finrank_ker
  let T := LinearMap.ker (f.domRestrict S)
  have he : T.map S.subtype = LinearMap.ker f := by
    unfold T
    rw [LinearMap.ker_domRestrict,Submodule.map_comap_eq,Submodule.range_subtype,inf_eq_right.mpr h]
  have hi : Function.Injective (S.subtype.domRestrict T) :=
    S.subtype_injective.comp T.subtype_injective
  have hd := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_domRestrict,he] at hd
  rw [LinearMap.range_domRestrict] at e
  rw [hd]; exact e

theorem shadow_dim {P : Batch L n} (h : Batch.Approaches O P) (d : ℕ) :
    finrank (Red O) (shadow O P d) + finrank L (Piece P.cols d) = n*(d+4)*(d+1) := by
  have e := image_rank (grid (Red O) n d) (red O (rels P.cols d))
    (le_trans (grid_kernel _ _ _) (Batch.initial h _))
  have g := (grid (Red O) n d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (grid_onto _ _ _),finrank_top,finrank_pi,finrank_pi] at g
  have j := Submodule.finrank_quotient_add_finrank (rels P.cols d)
  rw [finrank_pi] at j
  rw [red_rank] at e
  have a : Fintype.card (Grid n d) = n*(d+4)*(d+1) := by
    simp [Grid,Box,mul_assoc]
  unfold shadow Piece Raw
  rw [← a,← Nat.add_right_cancel_iff (n:=finrank (Red O) (LinearMap.ker (grid (Red O) n d)))]
  rw [add_right_comm, e,add_comm,j]
  exact g.symm

theorem many {P : Batch L n} (h : Batch.Approaches O P) (hl : Large P.cols) (d : ℕ) :
    n*(d+1)*(d+2) ≤ 2 * finrank (Red O) (shadow O P d) := by
  have e := shadow_dim h d
  have g := hl d
  have f : n*(d+1)*(d+2) + n*(d+1)*(d+6) = 2*(n*(d+4)*(d+1)) := by ring
  omega

def marks (S : Space K I) := univ.filter fun i => pin i ∈ S
def Split (S : Space K I) := ∀ v ∈ S, ∀ i, v i ≠ 0 → pin i ∈ S
theorem marked {S : Space K I} {i : I} : i ∈ marks S ↔ pin i ∈ S := by simp [marks]

theorem restrict_bound (S : Space K I) (s : Finset I)
    (h : ∀ v ∈ S, (∀ i ∈ s, v i = 0) → v = 0) : finrank K S ≤ s.card := by
  let f := (LinearMap.funLeft K K (Subtype.val : s → I)).domRestrict S
  have e : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact Subtype.ext (h x x.property fun i hi => congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩)
  simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective e

theorem marks_le (S : Space K I) : (marks S).card ≤ finrank K S := by
  let f := (LinearMap.funLeft K K (Subtype.val : marks S → I)).domRestrict S
  have e : Function.Surjective f := by
    rw [← LinearMap.range_eq_top,eq_top_iff]
    intro y _
    have h (i : marks S) : pin i ∈ LinearMap.range f := by
      refine ⟨⟨pin i.val,marked.mp i.property⟩,?_⟩
      ext j
      change (pin i.val : I → K) j.val = pin i j
      simp only [pin_at,Subtype.val_inj]
    rw [← rebuild y]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)
  simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_surjective e

theorem marks_eq {S : Space K I} (h : Split S) : (marks S).card = finrank K S := by
  refine le_antisymm (marks_le S) (restrict_bound S _ fun v hv he => ?_)
  ext i
  exact by_contra fun hn => hn (he i (marked.mpr (h v hv i hn)))

theorem split_of_size {S : Space K I} (h : finrank K S ≤ (marks S).card) : Split S := by
  let U := Submodule.span K (Set.range fun i : marks S => (pin i.val : I → K))
  have hu : U ≤ S := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact marked.mp i.property)
  have hm : marks S ⊆ marks U := fun i hi => marked.mpr (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  have he := Submodule.eq_of_le_of_finrank_le hu (h.trans ((card_le_card hm).trans (marks_le U)))
  intro v hv i hi
  by_contra hn
  rw [← he] at hv
  refine hi ((Submodule.span_le (p:=LinearMap.ker (LinearMap.proj i))).mpr ?_ hv)
  rintro _ ⟨j,rfl⟩
  have ne : i ≠ j.val := fun e => hn (e.symm ▸ marked.mp j.property)
  change (pin j.val : I → K) i = 0
  rw [pin_at,ite_eq_right ne]

def leading (S : Space K I) (w : I → ℤ) := univ.filter fun i =>
  ∃ v ∈ S, v i = 1 ∧ ∀ j, w j < w i → v j = 0
theorem leading_card (S : Space K I) (w : I → ℤ) : finrank K S ≤ (leading S w).card := by
  apply restrict_bound
  intro v hv H
  by_contra h
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! g; exact h (funext g)
  obtain ⟨i,hi,he⟩ := (univ.filter fun i => v i ≠ 0).exists_min_image w
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hn := (mem_filter.mp hi).2
  refine hn (H i (mem_filter.mpr ⟨mem_univ _,(v i)⁻¹ • v,S.smul_mem _ hv,inv_mul_cancel₀ hn,?_⟩))
  intro k hk
  have hz : v k = 0 := by
    by_contra hz
    exact (he _ (mem_filter.mpr ⟨mem_univ k,hz⟩)).not_gt hk
  simp [hz]
end Tapes.Rect
