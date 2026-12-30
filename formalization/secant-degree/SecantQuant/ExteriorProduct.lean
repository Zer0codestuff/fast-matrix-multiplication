import SecantQuant.Potential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-- Concrete exterior algebra `⋀ ℂ^N` represented by coordinates on subsets of `Fin N`. -/
abbrev ExtAlg (N : ℕ) := Finset (Fin N) → ℂ

/-- Shuffle sign `(-1)^{|{(a, b) ∈ A × B : b < a}|}` of merging disjoint subsets `A` and `B`. -/
def shuffleSign {N : ℕ} (A B : Finset (Fin N)) : ℂ :=
  (-1 : ℂ) ^ ((A ×ˢ B).filter fun p => p.2 < p.1).card

lemma shuffleSign_empty_left {N : ℕ} (B : Finset (Fin N)) : shuffleSign ∅ B = 1 := by
  simp [shuffleSign]

lemma shuffleSign_empty_right {N : ℕ} (A : Finset (Fin N)) : shuffleSign A ∅ = 1 := by
  simp [shuffleSign]

lemma shuffleSign_sq {N : ℕ} (A B : Finset (Fin N)) :
    shuffleSign A B * shuffleSign A B = 1 := by
  unfold shuffleSign
  rw [← mul_pow]
  simp

lemma shuffleSign_union_left {N : ℕ} {A₁ A₂ B : Finset (Fin N)} (hdisj : Disjoint A₁ A₂) :
    shuffleSign (A₁ ∪ A₂) B = shuffleSign A₁ B * shuffleSign A₂ B := by
  unfold shuffleSign
  rw [← pow_add]
  congr 1
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
  have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
  exact Finset.disjoint_left.mp hdisj h1 h2

lemma shuffleSign_union_right {N : ℕ} {A B₁ B₂ : Finset (Fin N)} (hdisj : Disjoint B₁ B₂) :
    shuffleSign A (B₁ ∪ B₂) = shuffleSign A B₁ * shuffleSign A B₂ := by
  unfold shuffleSign
  rw [← pow_add]
  congr 1
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
  have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2
  exact Finset.disjoint_left.mp hdisj h1 h2

lemma shuffleSign_assoc {N : ℕ} {A B C : Finset (Fin N)}
    (hAB : Disjoint A B) (hBC : Disjoint B C) :
    shuffleSign A B * shuffleSign (A ∪ B) C = shuffleSign B C * shuffleSign A (B ∪ C) := by
  rw [shuffleSign_union_left hAB, shuffleSign_union_right hBC]
  ring

lemma shuffleSign_comm {N : ℕ} {A B : Finset (Fin N)} (hAB : Disjoint A B) :
    shuffleSign A B * shuffleSign B A = (-1 : ℂ) ^ (A.card * B.card) := by
  unfold shuffleSign
  rw [← pow_add]
  congr 1
  have hswap : ((B ×ˢ A).filter fun p => p.2 < p.1).card =
      ((A ×ˢ B).filter fun p => p.1 < p.2).card :=
    Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        have h := Finset.mem_filter.mp hp
        have hprod := Finset.mem_product.mp h.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hprod.2, hprod.1⟩, h.2⟩)
      (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq => by
        have h := Finset.mem_filter.mp hq
        have hprod := Finset.mem_product.mp h.1
        exact ⟨(q.2, q.1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hprod.2, hprod.1⟩, h.2⟩, rfl⟩)
  rw [hswap, ← Finset.card_union_of_disjoint]
  · have hunion : ((A ×ˢ B).filter fun p => p.2 < p.1) ∪ ((A ×ˢ B).filter fun p => p.1 < p.2) =
        A ×ˢ B := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ⟨ha, hb⟩
        have hne : a ≠ b := fun h => Finset.disjoint_left.mp hAB ha (h ▸ hb)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨⟨ha, hb⟩, h⟩
        · exact Or.inl ⟨⟨ha, hb⟩, h⟩
    rw [hunion, Finset.card_product]
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2

/-- Unit element `1 ∈ ⋀^0 ℂ^N`. -/
def extOne {N : ℕ} : ExtAlg N := fun C => if C = ∅ then 1 else 0

/-- Exterior (wedge) product on `ExtAlg N`. -/
def wedge {N : ℕ} (x y : ExtAlg N) : ExtAlg N :=
  fun C => ∑ A ∈ C.powerset, shuffleSign A (C \ A) * x A * y (C \ A)

lemma wedge_one_left {N : ℕ} (x : ExtAlg N) : wedge extOne x = x := by
  funext C
  unfold wedge extOne
  rw [Finset.sum_eq_single ∅]
  · simp [shuffleSign_empty_left]
  · intro A _ hne; simp [hne]
  · intro h; exact (h (Finset.empty_mem_powerset C)).elim

lemma wedge_one_right {N : ℕ} (x : ExtAlg N) : wedge x extOne = x := by
  funext C
  unfold wedge extOne
  rw [Finset.sum_eq_single C]
  · simp [shuffleSign_empty_right]
  · intro A hA hne
    have hne' : C \ A ≠ ∅ := by
      intro h0
      have hsub := Finset.mem_powerset.mp hA
      have := Finset.sdiff_eq_empty_iff_subset.mp h0
      exact hne (Finset.Subset.antisymm hsub this)
    simp [hne']
  · intro h; exact (h (Finset.mem_powerset_self C)).elim

lemma wedge_zero_left {N : ℕ} (y : ExtAlg N) : wedge (0 : ExtAlg N) y = 0 := by
  funext C; simp [wedge]

lemma wedge_zero_right {N : ℕ} (x : ExtAlg N) : wedge x (0 : ExtAlg N) = 0 := by
  funext C; simp [wedge]

lemma wedge_add_left {N : ℕ} (x₁ x₂ y : ExtAlg N) :
    wedge (x₁ + x₂) y = wedge x₁ y + wedge x₂ y := by
  funext C
  simp only [wedge, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma wedge_add_right {N : ℕ} (x y₁ y₂ : ExtAlg N) :
    wedge x (y₁ + y₂) = wedge x y₁ + wedge x y₂ := by
  funext C
  simp only [wedge, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma wedge_smul_left {N : ℕ} (c : ℂ) (x y : ExtAlg N) :
    wedge (c • x) y = c • wedge x y := by
  funext C
  simp only [wedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => by ring

lemma wedge_smul_right {N : ℕ} (c : ℂ) (x y : ExtAlg N) :
    wedge x (c • y) = c • wedge x y := by
  funext C
  simp only [wedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => by ring

/-- Associativity of the exterior product. -/
theorem wedge_assoc {N : ℕ} (x y z : ExtAlg N) :
    wedge (wedge x y) z = wedge x (wedge y z) := by
  funext S
  unfold wedge
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  -- Both sides sum over ordered triples (A, B, C) of pairwise disjoint subsets with A ∪ B ∪ C = S
  let T := (S.powerset ×ˢ S.powerset).filter fun p => Disjoint p.1 p.2 ∧ p.1 ∪ p.2 ⊆ S
  have hlhs :
      ∑ D ∈ S.powerset, ∑ A ∈ D.powerset,
        shuffleSign D (S \ D) * (shuffleSign A (D \ A) * x A * y (D \ A)) * z (S \ D) =
      ∑ p ∈ T, shuffleSign p.1 p.2 * shuffleSign (p.1 ∪ p.2) (S \ (p.1 ∪ p.2)) *
        x p.1 * y p.2 * z (S \ (p.1 ∪ p.2)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => (q.2, q.1 \ q.2)) ?_ ?_ ?_ ?_
    · intro ⟨D, A⟩ hq
      have hD := Finset.mem_powerset.mp (Finset.mem_sigma.mp hq).1
      have hA := Finset.mem_powerset.mp (Finset.mem_sigma.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (hA.trans hD),
         Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hD)⟩,
        Finset.disjoint_sdiff, ?_⟩
      rwa [Finset.union_sdiff_of_subset hA]
    · intro ⟨D₁, A₁⟩ hq₁ ⟨D₂, A₂⟩ hq₂ h
      have hA₁ := Finset.mem_powerset.mp (Finset.mem_sigma.mp hq₁).2
      have hA₂ := Finset.mem_powerset.mp (Finset.mem_sigma.mp hq₂).2
      have hAeq : A₁ = A₂ := congrArg Prod.fst h
      have hBeq : D₁ \ A₁ = D₂ \ A₂ := congrArg Prod.snd h
      have hDeq : D₁ = D₂ := by
        change A₁ ⊆ D₁ at hA₁
        change A₂ ⊆ D₂ at hA₂
        rw [← Finset.union_sdiff_of_subset hA₁, ← Finset.union_sdiff_of_subset hA₂, hBeq, hAeq]
      exact Sigma.ext hDeq (heq_of_eq hAeq)
    · intro ⟨A, B⟩ hp
      have h := Finset.mem_filter.mp hp
      refine ⟨⟨A ∪ B, A⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_powerset.mpr h.2.2, Finset.mem_powerset.mpr Finset.subset_union_left⟩, ?_⟩
      simp [Finset.union_sdiff_cancel_left h.2.1]
    · intro ⟨D, A⟩ hq
      have hA := Finset.mem_powerset.mp (Finset.mem_sigma.mp hq).2
      rw [Finset.union_sdiff_of_subset hA]
      ring
  have hrhs :
      ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset,
        shuffleSign A (S \ A) * x A * (shuffleSign B ((S \ A) \ B) * y B * z ((S \ A) \ B)) =
      ∑ p ∈ T, shuffleSign p.2 (S \ (p.1 ∪ p.2)) * shuffleSign p.1 (p.2 ∪ (S \ (p.1 ∪ p.2))) *
        x p.1 * y p.2 * z (S \ (p.1 ∪ p.2)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => (q.1, q.2)) ?_ ?_ ?_ ?_
    · intro ⟨A, B⟩ hq
      have hA := Finset.mem_powerset.mp (Finset.mem_sigma.mp hq).1
      have hB := Finset.mem_powerset.mp (Finset.mem_sigma.mp hq).2
      have hdisj : Disjoint A B := Finset.disjoint_sdiff.mono_right hB
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hA,
         Finset.mem_powerset.mpr (hB.trans Finset.sdiff_subset)⟩,
        hdisj, Finset.union_subset hA (hB.trans Finset.sdiff_subset)⟩
    · intro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ h
      exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
    · intro ⟨A, B⟩ hp
      have h := Finset.mem_filter.mp hp
      have hA := (Finset.mem_product.mp h.1).1
      have hBsub : B ⊆ S \ A := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨h.2.2 (Finset.mem_union_right A hx),
          fun hxA => Finset.disjoint_left.mp h.2.1 hxA hx⟩
      exact ⟨⟨A, B⟩, Finset.mem_sigma.mpr ⟨hA, Finset.mem_powerset.mpr hBsub⟩, rfl⟩
    · intro ⟨A, B⟩ hq
      have hB := Finset.mem_powerset.mp (Finset.mem_sigma.mp hq).2
      have h1 : (S \ A) \ B = S \ (A ∪ B) := by
        ext i
        simp only [mem_sdiff, mem_union]
        tauto
      have h2 : B ∪ (S \ (A ∪ B)) = S \ A := by
        rw [← h1, Finset.union_sdiff_of_subset hB]
      rw [h1, h2]
      ring
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun ⟨A, B⟩ hp => ?_
  have h := Finset.mem_filter.mp hp
  have hBC : Disjoint B (S \ (A ∪ B)) := Finset.disjoint_sdiff.mono_left Finset.subset_union_right
  rw [shuffleSign_assoc h.2.1 hBC]

/-- Even-degree exterior elements commute with every element of `ExtAlg N`. -/
def IsEvenExt {N : ℕ} (x : ExtAlg N) : Prop :=
  ∀ A, Odd A.card → x A = 0

theorem wedge_comm_of_even {N : ℕ} {x : ExtAlg N} (hx : IsEvenExt x) (y : ExtAlg N) :
    wedge x y = wedge y x := by
  funext C
  unfold wedge
  refine Finset.sum_bij (fun A _ => C \ A)
    (fun A _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun A₁ hA₁ A₂ hA₂ h => by
      have h1 := Finset.mem_powerset.mp hA₁
      have h2 := Finset.mem_powerset.mp hA₂
      rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, h])
    (fun B hB => ⟨C \ B, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)⟩)
    (fun A hA => ?_)
  have hsub := Finset.mem_powerset.mp hA
  rw [Finset.sdiff_sdiff_eq_self hsub]
  rcases Nat.even_or_odd A.card with hev | hodd
  · have hcomm := shuffleSign_comm (A := A) (B := C \ A) Finset.disjoint_sdiff
    have hmul_even : Even (A.card * (C \ A).card) := hev.mul_right _
    rw [hmul_even.neg_one_pow] at hcomm
    have hsgn : shuffleSign A (C \ A) = shuffleSign (C \ A) A := by
      have h1 := congrArg (· * shuffleSign (C \ A) A) hcomm
      simp only [mul_assoc, shuffleSign_sq, mul_one, one_mul] at h1
      exact h1
    rw [hsgn]
    ring
  · rw [hx A hodd]
    ring

end SecantQuant
