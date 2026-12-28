module

public import BinaryMatroid.Compiler
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Defs

@[expose] public section
noncomputable section
namespace BinaryMatroid
open Module Submodule Set

abbrev Bit := ZMod 2
abbrev Representation (E : Type) (r : ℕ) := E → Word Bit r

variable {F V I E : Type} [Field F] [Algebra Bit F] [AddCommGroup V]
  [Module F V] [Module Bit V] [IsScalarTower Bit F V] {h m d r : ℕ}

def groupCols (θ : Basis (Fin h) Bit F) (v : I → V) (p : Fin h × I) := θ p.1 • v p.2

theorem group_span (θ : Basis (Fin h) Bit F) (v : I → V) :
    span Bit (Set.range (groupCols θ v)) = (span F (Set.range v)).restrictScalars Bit := by
  let S := span Bit (Set.range (groupCols θ v))
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨l,i⟩, rfl⟩
    exact (span F (Set.range v)).smul_mem (θ l) (subset_span ⟨i,rfl⟩)
  · intro x hx
    suffices ∀ c : F, c • x ∈ S by simpa using this 1
    change x ∈ span F (Set.range v) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      intro c
      rw [← θ.sum_repr c, Finset.sum_smul]
      apply S.sum_mem
      intro l _
      rw [smul_assoc]
      exact S.smul_mem _ (subset_span ⟨(l,i), rfl⟩)
    | zero => intro c; simp
    | add x y _ _ hx hy => intro c; rw [smul_add]; exact S.add_mem (hx c) (hy c)
    | smul a x _ hx => intro c; rw [smul_smul]; exact hx _

theorem group_rank (θ : Basis (Fin h) Bit F) (v : I → V) :
    rk Bit (groupCols θ v) = h * rk F v := by
  rw [rk, group_span]
  have e := Module.finrank_mul_finrank Bit F (span F (Set.range v))
  rw [finrank_eq_card_basis θ, Fintype.card_fin] at e
  exact e.symm

def rankOn (M : Representation E r) (S : Set E) := finrank Bit (span Bit (M '' S))
def Indep (M : Representation E r) (S : Set E) := LinearIndepOn Bit M S
def Base (M : Representation E r) (S : Set E) :=
  Indep M S ∧ span Bit (M '' S) = ⊤

variable [Finite E] {M : Representation E r} {S X : Set E}

theorem indep_iff : Indep M S ↔ S.ncard = rankOn M S := by
  classical
  let := Fintype.ofFinite S
  rw [rankOn, image_eq_range, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact independent_iff _

theorem base_size (hb : Base M S) : S.ncard = r := by
  rw [indep_iff.mp hb.1, rankOn, hb.2, finrank_top, finrank_fin_fun]

theorem inter_bound (hi : Indep M S) (X : Set E) : (S ∩ X).ncard ≤ rankOn M X := by
  rw [indep_iff.mp (show Indep M (S ∩ X) from LinearIndepOn.mono hi inter_subset_left)]
  exact finrank_mono (span_mono (image_mono inter_subset_right))

theorem attain (hb : Base M S) (X : Set E) :
    ∃ B, Base M B ∧ (B ∩ X).ncard = rankOn M X := by
  have he : LinearIndepOn Bit M ∅ := linearIndepOn_empty _ _
  let J := he.extend (empty_subset X)
  have hj : LinearIndepOn Bit M J := he.linearIndepOn_extend _
  let B := hj.extend (subset_univ J)
  have hB : Base M B := by
    refine ⟨hj.linearIndepOn_extend _, ?_⟩
    rw [show span Bit (M '' B) = _ from hj.span_image_extend_eq_span_image (subset_univ J)]
    exact top_unique (hb.2 ▸ show span Bit (M '' S) ≤ span Bit (M '' univ) from
      span_mono (image_mono (subset_univ S)))
  refine ⟨B,hB,le_antisymm (inter_bound hB.1 X) ?_⟩
  have hJ : J.ncard = rankOn M X := by
    rw [indep_iff.mp (show Indep M J from hj), rankOn, rankOn,
      he.span_image_extend_eq_span_image (empty_subset X)]
  rw [← hJ]
  exact Set.ncard_le_ncard (subset_inter (hj.subset_extend _) (he.extend_subset _))

omit [Field F] [Algebra Bit F] in
def dist (x y : Word F m) := {i | x i ≠ y i}.ncard

abbrev Padded (F : Type) (m h p : ℕ) := (Fin h × (Fin m × F)) ⊕ Fin p

variable {p : ℕ}

def label (z : Word F m) (t : Fin h × Fin m) : Padded F m h p :=
  Sum.inl (t.1,t.2,z t.2)
def pick (h p : ℕ) (z : Word F m) := Set.range (label (h := h) (p := p) z)

omit [Field F] [Algebra Bit F] in
theorem label_inj (z : Word F m) : Function.Injective (label (h := h) (p := p) z) := by
  rintro ⟨i,j⟩ ⟨l,k⟩ he
  simp [label] at he
  exact Prod.ext he.1 he.2.1

omit [Field F] [Algebra Bit F] in
theorem pick_size (h p : ℕ) (z : Word F m) : (pick h p z).ncard = h * m := by
  simp [pick, ncard_range_of_injective (label_inj _), Nat.card_eq_fintype_card]

omit [Field F] [Algebra Bit F] in
theorem pick_inter (h p : ℕ) (x y : Word F m) :
    (pick h p y ∩ pick h p x).ncard = h * (m - dist x y) := by
  let U := {i | x i ≠ y i}
  have eq : pick h p y ∩ pick h p x =
      label y '' ((univ : Set (Fin h)) ×ˢ ((univ : Set (Fin m)) \ U)) := by
    ext a
    constructor
    · rintro ⟨⟨⟨l,i⟩,rfl⟩,⟨⟨k,j⟩,he⟩⟩
      simp [label] at he
      obtain ⟨rfl,rfl,he⟩ := he
      exact ⟨_, ⟨mem_univ _, mem_univ _, not_not.mpr he⟩, rfl⟩
    · rintro ⟨⟨l,i⟩,⟨_,_,hi⟩,rfl⟩
      have hh : x i = y i := not_not.mp hi
      exact ⟨⟨_,rfl⟩,⟨(l,i),by simp [label,hh]⟩⟩
  rw [eq, ncard_image_of_injective _ (label_inj _), ncard_prod, ncard_sdiff (subset_univ U)]
  simp [dist,U,Nat.card_eq_fintype_card]

omit [Field F] [Algebra Bit F] in
theorem dist_le (x y : Word F m) : dist x y ≤ m := by
  simpa [dist,Nat.card_eq_fintype_card] using ncard_le_ncard (subset_univ {i | x i ≠ y i})

namespace Defect
variable (A : Defect F m d) (θ : Basis (Fin h) Bit F) [Finite F]

def coords : A.Space ≃ₗ[F] Word F m := LinearEquiv.ofFinrankEq _ _
  (A.space_dim.trans (finrank_fin_fun F).symm)

def binCoords (θ : Basis (Fin h) Bit F) : Word F m ≃ₗ[Bit] Word Bit (h*m) :=
  have : Module.Finite Bit F := Module.Finite.of_basis θ
  LinearEquiv.ofFinrankEq _ _ (by
    rw [← finrank_mul_finrank Bit F, finrank_eq_card_basis θ, Fintype.card_fin,
      finrank_fin_fun, finrank_fin_fun])

def rep (p : ℕ) : Representation (Padded F m h p) (h*m) :=
  Sum.elim (fun t => binCoords θ (θ t.1 • A.coords (A.col t.2.1 t.2.2))) (fun _ => 0)

def matrix (p : ℕ) : Matrix (Fin (h*m)) (Padded F m h p) Bit :=
  fun i j => A.rep θ p j i

omit [Finite F] in
theorem loops_zero (i : Fin p) : A.rep θ p (.inr i) = 0 := rfl

omit [Field F] [Algebra Bit F] in
theorem ground_size (p : ℕ) :
    Nat.card (Padded F m h p) = h*m*Nat.card F + p := by
  simp [Nat.card_sum, Nat.card_prod, Nat.mul_assoc]

omit [Finite F] in
theorem pick_rank (p : ℕ) (z : Word F m) :
    rankOn (A.rep θ p) (pick h p z) = h * rk F (fun i => A.col i (z i)) := by
  let v := fun i => A.col i (z i)
  have e : ∀ {K U W J : Type} [Field K] [AddCommGroup U] [Module K U]
      [AddCommGroup W] [Module K W] (f : U ≃ₗ[K] W) (w : J → U),
      rk K (f ∘ w) = rk K w := by
    intro K U W J _ _ _ _ _ f w
    change rk K (f.toLinearMap ∘ w) = _
    rw [rk, Set.range_comp, ← Submodule.map_span f.toLinearMap, map_dim _ f.injective]
    rfl
  rw [rankOn, pick, ← Set.range_comp]
  change rk Bit (binCoords θ ∘ groupCols θ (A.coords ∘ v)) = _
  rw [e, group_rank, e]

omit [Finite F] in
theorem binary_center (p : ℕ) {x} (hx : x ∈ A.C) :
    rankOn (A.rep θ p) (pick h p x) = h * (m-d) := by
  rw [A.pick_rank, A.center_rank hx]

theorem binary_basis (p : ℕ) {x} (hx : x ∈ A.C) :
    Base (A.rep θ p) (pick h p (A.s+x)) := by
  have hr := A.pick_rank θ p (A.s+x)
  rw [A.shift_rank hx] at hr
  exact ⟨indep_iff.mpr ((pick_size _ _ _).trans hr.symm),
    eq_top_of_finrank_eq (hr.trans (finrank_fin_fun Bit).symm)⟩

end Defect
end BinaryMatroid
