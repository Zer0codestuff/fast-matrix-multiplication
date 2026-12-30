import SecantCubic.Format
import SecantDegree.Power
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Span.Basic

noncomputable section

namespace SecantCubic

open Finset Equiv MvPolynomial SecantDegree
open scoped Classical ComplexConjugate

section WordsAndForms

variable {κ : CubicFormat} {D : κ.Color → ℕ} {T : Type}

/-- Elementary word assigning a coordinate in `Fin (D c)` to each slot `t` and internal
position `j : Fin (kappa.mult c)` of color `c`. -/
abbrev CubicWord (κ : CubicFormat) (D : κ.Color → ℕ) (T : Type*) :=
  (c : κ.Color) → T × Fin (κ.mult c) → Fin (D c)

/-- Multilinear form tensor in the dual tensor power of lengths `kappa_c * |T|`. -/
abbrev CubicForm (κ : CubicFormat) (D : κ.Color → ℕ) (T : Type*) :=
  CubicWord κ D T → ℂ

/-- Action of independent per-color permutations on elementary words. -/
def moveCubicWord (π : (c : κ.Color) → Perm (T × Fin (κ.mult c)))
    (w : CubicWord κ D T) : CubicWord κ D T :=
  fun c p => w c (π c p)

/-- Simultaneous slot permutation acting uniformly across all colors and internal positions. -/
def slotPerm (σ : Perm T) : (c : κ.Color) → Perm (T × Fin (κ.mult c)) :=
  fun _ => Equiv.prodCongr σ (Equiv.refl _)

/-- Internal equal-color permutation within each slot and color. -/
def internalPerm (τ : T → (c : κ.Color) → Perm (Fin (κ.mult c))) :
    (c : κ.Color) → Perm (T × Fin (κ.mult c)) :=
  fun c =>
    { toFun := fun ⟨t, j⟩ => ⟨t, τ t c j⟩
      invFun := fun ⟨t, j⟩ => ⟨t, (τ t c).symm j⟩
      left_inv := fun ⟨t, j⟩ => by simp
      right_inv := fun ⟨t, j⟩ => by simp }

/-- Invariance under all simultaneous slot permutations and all internal equal-color permutations
(Section 3). -/
def CubicInv (f : CubicForm κ D T) : Prop :=
  (∀ σ : Perm T, ∀ w, f (moveCubicWord (slotPerm σ) w) = f w) ∧
  (∀ τ : T → (c : κ.Color) → Perm (Fin (κ.mult c)), ∀ w,
    f (moveCubicWord (internalPerm τ) w) = f w)

/-- Sort a `Fin k -> Fin d` tuple into its canonical monotone representative. -/
def sortTuple {d k : ℕ} (g : Fin k → Fin d) : MonotoneTuple d k :=
  ⟨g ∘ Tuple.sort g, Tuple.monotone_sort g⟩

theorem sortTuple_comp_perm {d k : ℕ} (g : Fin k → Fin d) (π : Perm (Fin k)) :
    sortTuple (g ∘ π) = sortTuple g := by
  apply Subtype.ext
  have hsort : ∀ (h : Fin k → Fin d), (List.ofFn (h ∘ Tuple.sort h)).Pairwise (· ≤ ·) := fun h => by
    rw [List.pairwise_iff_getElem]
    intro i j _ _ hij
    simp only [List.getElem_ofFn]
    exact Tuple.monotone_sort h (Fin.mk_le_mk.mpr hij.le)
  have hperm : (List.ofFn ((g ∘ π) ∘ Tuple.sort (g ∘ π))).Perm (List.ofFn (g ∘ Tuple.sort g)) := by
    rw [List.perm_iff_count]
    intro x
    have hbij : ∀ (h : Fin k → Fin d) (σ : Perm (Fin k)),
        (univ.filter fun j => h (σ j) = x).card = (univ.filter fun j => h j = x).card := by
      intro h σ
      refine Finset.card_bij (fun j _ => σ j)
        (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
        (fun _ _ _ _ heq => σ.injective heq)
        (fun j hj => ⟨σ⁻¹ j, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hj).2⟩, by simp⟩)
    have hcnt : ∀ (h : Fin k → Fin d),
        (List.ofFn h).count x = (univ.filter fun j => h j = x).card := fun h => by
      rw [List.count_ofFn]
    rw [hcnt, hcnt]
    exact (hbij g ((Tuple.sort (g ∘ π)).trans π)).trans (hbij g (Tuple.sort g)).symm
  have hlist := List.Perm.eq_of_pairwise' (hsort (g ∘ π)) (hsort g) hperm
  funext j
  have hget := congrArg (fun l : List (Fin d) => l[j.val]?) hlist
  simpa [sortTuple, List.getElem?_ofFn, j.isLt] using hget

/-- Canonical symmetric multi-index read from slot `t` of an elementary word. -/
def slotIdx (w : CubicWord κ D T) (t : T) : SymBasisIdx κ D :=
  fun c => sortTuple (fun j => w c (t, j))

/-- Evaluation of a polarized form on a symmetric tensor `x : SymTensor kappa D`. -/
def cubicDiag [Fintype T] (f : CubicForm κ D T) (x : SymTensor κ D) : ℂ :=
  ∑ w : CubicWord κ D T, f w * ∏ t : T, x (slotIdx w t)

/-- Evaluation of a polarized form on a list of symmetric tensors `x : T -> SymTensor kappa D`. -/
def cubicEval [Fintype T] (f : CubicForm κ D T) (x : T → SymTensor κ D) : ℂ :=
  ∑ w : CubicWord κ D T, f w * ∏ t : T, x t (slotIdx w t)

theorem cubicEval_const [Fintype T] (f : CubicForm κ D T) (x : SymTensor κ D) :
    cubicEval f (fun _ => x) = cubicDiag f x := rfl

theorem cubicEval_perm [Fintype T] {f : CubicForm κ D T} (hf : CubicInv f)
    (σ : Perm T) (x : T → SymTensor κ D) :
    cubicEval f (x ∘ σ) = cubicEval f x := by
  let e : CubicWord κ D T ≃ CubicWord κ D T :=
    { toFun := moveCubicWord (slotPerm σ)
      invFun := moveCubicWord (slotPerm σ⁻¹)
      left_inv := fun w => by funext c ⟨t, j⟩; simp [moveCubicWord, slotPerm]
      right_inv := fun w => by funext c ⟨t, j⟩; simp [moveCubicWord, slotPerm] }
  refine (Fintype.sum_equiv e _ _ fun w => ?_).symm
  change f w * ∏ t : T, x t (slotIdx w t) =
    f (moveCubicWord (slotPerm σ) w) * ∏ t : T, (x ∘ σ) t (slotIdx (moveCubicWord (slotPerm σ) w) t)
  rw [hf.1 σ w]
  congr 1
  refine (Equiv.prod_comp σ (fun t => x t (slotIdx w t))).symm.trans ?_
  refine prod_congr rfl fun t _ => ?_
  rfl

/-- Permutations of `T x Fin (mult c)` supported inside `S x Fin (mult c)`. -/
def blockPerm [DecidableEq T] (S : Finset T)
    (π : (c : κ.Color) → Perm (↥S × Fin (κ.mult c))) :
    (c : κ.Color) → Perm (T × Fin (κ.mult c)) :=
  fun c =>
    { toFun := fun u =>
        if h : u.1 ∈ S then ((π c (⟨u.1, h⟩, u.2)).1.val, (π c (⟨u.1, h⟩, u.2)).2) else u
      invFun := fun u =>
        if h : u.1 ∈ S then (((π c)⁻¹ (⟨u.1, h⟩, u.2)).1.val, ((π c)⁻¹ (⟨u.1, h⟩, u.2)).2) else u
      left_inv := fun ⟨t, j⟩ => by
        by_cases h : t ∈ S
        · have h' : (π c (⟨t, h⟩, j)).1.val ∈ S := (π c (⟨t, h⟩, j)).1.property
          simp [h, h']
        · simp [h]
      right_inv := fun ⟨t, j⟩ => by
        by_cases h : t ∈ S
        · have h' : ((π c)⁻¹ (⟨t, h⟩, j)).1.val ∈ S := ((π c)⁻¹ (⟨t, h⟩, j)).1.property
          simp [h, h']
        · simp [h] }

/-- Orthogonal block projector `P_S` averaging independently over all `kappa_c * |S|`
positions of each color `c` in `S` (Section 3). -/
def cubicProject [DecidableEq T] (S : Finset T) (f : CubicForm κ D T) : CubicForm κ D T :=
  let G := (c : κ.Color) → Perm (↥S × Fin (κ.mult c))
  fun w => ((Fintype.card G : ℂ)⁻¹) * ∑ π : G, f (moveCubicWord (blockPerm S π) w)

/-- Sequential application of a list of block projectors. -/
def cubicProjections [DecidableEq T] : List (Finset T) → CubicForm κ D T → CubicForm κ D T
  | [], f => f
  | S :: L, f => cubicProjections L (cubicProject S f)

theorem moveCubicWord_mul (π₁ π₂ : (c : κ.Color) → Perm (T × Fin (κ.mult c)))
    (w : CubicWord κ D T) :
    moveCubicWord π₁ (moveCubicWord π₂ w) = moveCubicWord (fun c => π₂ c * π₁ c) w := by
  funext c p; rfl

theorem blockPerm_mul [DecidableEq T] (S : Finset T)
    (π₁ π₂ : (c : κ.Color) → Perm (↥S × Fin (κ.mult c))) :
    (fun c => blockPerm S π₁ c * blockPerm S π₂ c) =
      blockPerm S (fun c => π₁ c * π₂ c) := by
  funext c; ext ⟨t, j⟩
  · by_cases h : t ∈ S
    · have h' : (π₂ c (⟨t, h⟩, j)).1.val ∈ S := (π₂ c (⟨t, h⟩, j)).1.property
      simp [blockPerm, h, h']
    · simp [blockPerm, h]
  · by_cases h : t ∈ S
    · have h' : (π₂ c (⟨t, h⟩, j)).1.val ∈ S := (π₂ c (⟨t, h⟩, j)).1.property
      simp [blockPerm, h, h']
    · simp [blockPerm, h]

theorem cubicProject_zero [DecidableEq T] (S : Finset T) :
    cubicProject S (0 : CubicForm κ D T) = 0 := by
  funext w; simp [cubicProject]

theorem cubicProject_idem [DecidableEq T] (S : Finset T) (f : CubicForm κ D T) :
    cubicProject S (cubicProject S f) = cubicProject S f := by
  funext w
  let G := (c : κ.Color) → Perm (↥S × Fin (κ.mult c))
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold cubicProject
  simp_rw [← Finset.mul_sum, ← mul_assoc]
  have hinner : ∀ π : G,
      (∑ σ : G, f (moveCubicWord (blockPerm S σ) (moveCubicWord (blockPerm S π) w))) =
      ∑ τ : G, f (moveCubicWord (blockPerm S τ) w) := by
    intro π
    refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
    rw [moveCubicWord_mul, blockPerm_mul]
    rfl
  rw [sum_congr rfl fun π _ => hinner π, sum_const, card_univ, nsmul_eq_mul]
  calc
    (Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ *
        ((Fintype.card G : ℂ) * ∑ τ : G, f (moveCubicWord (blockPerm S τ) w))
      = ((Fintype.card G : ℂ)⁻¹ * ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ))) *
        ∑ τ : G, f (moveCubicWord (blockPerm S τ) w) := by ring
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ τ : G, f (moveCubicWord (blockPerm S τ) w) := by
        rw [inv_mul_cancel₀ hcard, mul_one]

theorem cubicProject_commute [DecidableEq T] {S U : Finset T} (h : Disjoint S U)
    (f : CubicForm κ D T) :
    cubicProject S (cubicProject U f) = cubicProject U (cubicProject S f) := by
  funext w
  let GS := (c : κ.Color) → Perm (↥S × Fin (κ.mult c))
  let GU := (c : κ.Color) → Perm (↥U × Fin (κ.mult c))
  unfold cubicProject
  simp_rw [← Finset.mul_sum, ← mul_assoc]
  change (Fintype.card GS : ℂ)⁻¹ * (Fintype.card GU : ℂ)⁻¹ *
      ∑ σ : GS, ∑ π : GU, f (moveCubicWord (blockPerm U π) (moveCubicWord (blockPerm S σ) w)) =
    (Fintype.card GU : ℂ)⁻¹ * (Fintype.card GS : ℂ)⁻¹ *
      ∑ π : GU, ∑ σ : GS, f (moveCubicWord (blockPerm S σ) (moveCubicWord (blockPerm U π) w))
  rw [mul_comm ((Fintype.card GS : ℂ)⁻¹) ((Fintype.card GU : ℂ)⁻¹)]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun π _ => sum_congr rfl fun σ _ => ?_
  congr 1
  rw [moveCubicWord_mul, moveCubicWord_mul]
  congr 1
  funext c
  apply Perm.Disjoint.commute
  intro ⟨t, j⟩
  by_cases htS : t ∈ S
  · right
    have htU : t ∉ U := disjoint_left.mp h htS
    change (if h' : t ∈ U then _ else (t, j)) = (t, j)
    rw [dif_neg htU]
  · left
    change (if h' : t ∈ S then _ else (t, j)) = (t, j)
    rw [dif_neg htS]

/-- Absorption: projecting a subblock `U ⊆ S` before `S` is absorbed by `P_S`. -/
theorem cubicProject_absorb [DecidableEq T] {U S : Finset T} (hUS : U ⊆ S)
    (f : CubicForm κ D T) :
    cubicProject S (cubicProject U f) = cubicProject S f := by
  let GU := (c : κ.Color) → Perm (↥U × Fin (κ.mult c))
  let GS := (c : κ.Color) → Perm (↥S × Fin (κ.mult c))
  let emb : GU → GS := fun π c =>
    { toFun := fun ⟨t, j⟩ =>
        if h : t.val ∈ U then (⟨(π c (⟨t.val, h⟩, j)).1.val, hUS (π c (⟨t.val, h⟩, j)).1.property⟩, (π c (⟨t.val, h⟩, j)).2)
        else ⟨t, j⟩
      invFun := fun ⟨t, j⟩ =>
        if h : t.val ∈ U then (⟨((π c)⁻¹ (⟨t.val, h⟩, j)).1.val, hUS ((π c)⁻¹ (⟨t.val, h⟩, j)).1.property⟩, ((π c)⁻¹ (⟨t.val, h⟩, j)).2)
        else ⟨t, j⟩
      left_inv := fun ⟨t, j⟩ => by
        by_cases h : t.val ∈ U
        · have h' : (π c (⟨t.val, h⟩, j)).1.val ∈ U := (π c (⟨t.val, h⟩, j)).1.property
          simp [h, h']
        · simp [h]
      right_inv := fun ⟨t, j⟩ => by
        by_cases h : t.val ∈ U
        · have h' : ((π c)⁻¹ (⟨t.val, h⟩, j)).1.val ∈ U := ((π c)⁻¹ (⟨t.val, h⟩, j)).1.property
          simp [h, h']
        · simp [h] }
  have hemb : ∀ (π : GU) (c : κ.Color), blockPerm S (emb π) c = blockPerm U π c := by
    intro π c
    ext ⟨t, j⟩
    · by_cases htU : t ∈ U
      · simp [blockPerm, emb, htU, hUS htU]
      · by_cases htS : t ∈ S <;> simp [blockPerm, emb, htU, htS]
    · by_cases htU : t ∈ U
      · simp [blockPerm, emb, htU, hUS htU]
      · by_cases htS : t ∈ S <;> simp [blockPerm, emb, htU, htS]
  funext w
  unfold cubicProject
  have hcardU : (Fintype.card GU : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [← Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have hinner : ∀ π : GU,
      (∑ σ : GS, f (moveCubicWord (blockPerm U π) (moveCubicWord (blockPerm S σ) w))) =
      ∑ τ : GS, f (moveCubicWord (blockPerm S τ) w) := by
    intro π
    refine Fintype.sum_equiv (Equiv.mulRight (emb π)) _ _ fun σ => ?_
    rw [moveCubicWord_mul]
    have hmul : (fun c => blockPerm S σ c * blockPerm U π c) = blockPerm S (fun c => σ c * emb π c) := by
      funext c
      rw [← hemb π c]
      exact congrFun (blockPerm_mul S σ (emb π)) c
    rw [hmul]
    rfl
  rw [sum_congr rfl fun π _ => hinner π, sum_const, card_univ, nsmul_eq_mul]
  calc
    (Fintype.card GS : ℂ)⁻¹ * (Fintype.card GU : ℂ)⁻¹ *
        ((Fintype.card GU : ℂ) * ∑ τ : GS, f (moveCubicWord (blockPerm S τ) w))
      = ((Fintype.card GS : ℂ)⁻¹ * ((Fintype.card GU : ℂ)⁻¹ * (Fintype.card GU : ℂ))) *
        ∑ τ : GS, f (moveCubicWord (blockPerm S τ) w) := by ring
    _ = (Fintype.card GS : ℂ)⁻¹ * ∑ τ : GS, f (moveCubicWord (blockPerm S τ) w) := by
        rw [inv_mul_cancel₀ hcardU, mul_one]

/-- `cubicProject S` is self-adjoint with respect to `SecantDegree.dot`. -/
theorem cubicProject_selfAdjoint [Fintype T] [DecidableEq T] (S : Finset T)
    (f g : CubicForm κ D T) :
    dot (cubicProject S f) g = dot f (cubicProject S g) := by
  let G := (c : κ.Color) → Perm (↥S × Fin (κ.mult c))
  unfold dot cubicProject
  simp_rw [map_mul, map_inv₀, map_natCast, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun π => ?_
  let e : CubicWord κ D T ≃ CubicWord κ D T :=
    { toFun := moveCubicWord (blockPerm S π)
      invFun := moveCubicWord (blockPerm S (fun c => (π c)⁻¹))
      left_inv := fun w => by
        rw [moveCubicWord_mul, blockPerm_mul]
        funext c ⟨t, j⟩
        by_cases h : t ∈ S
        · simp [moveCubicWord, blockPerm, h]
        · simp [moveCubicWord, blockPerm, h]
      right_inv := fun w => by
        rw [moveCubicWord_mul, blockPerm_mul]
        funext c ⟨t, j⟩
        by_cases h : t ∈ S
        · simp [moveCubicWord, blockPerm, h]
        · simp [moveCubicWord, blockPerm, h] }
  refine Fintype.sum_equiv e _ _ fun w => ?_
  have hback : moveCubicWord (blockPerm S π⁻¹) (moveCubicWord (blockPerm S π) w) = w := by
    rw [moveCubicWord_mul, blockPerm_mul]
    funext c ⟨t, j⟩
    by_cases h : t ∈ S
    · simp [moveCubicWord, blockPerm, h]
    · simp [moveCubicWord, blockPerm, h]
  change g w * ((Fintype.card G : ℂ)⁻¹ * conj (f (e w))) =
    (Fintype.card G : ℂ)⁻¹ * g (moveCubicWord (blockPerm S π⁻¹) (moveCubicWord (blockPerm S π) w)) *
      conj (f (e w))
  rw [hback]
  ring

/-- `cubicProject S f` is invariant under every permutation supported inside `S`. -/
theorem cubicProject_sym [DecidableEq T] (S : Finset T) (f : CubicForm κ D T)
    (π : (c : κ.Color) → Perm (T × Fin (κ.mult c)))
    (hπ : ∀ c t j, t ∉ S → π c (t, j) = (t, j)) (w : CubicWord κ D T) :
    cubicProject S f (moveCubicWord π w) = cubicProject S f w := by
  let G := (c : κ.Color) → Perm (↥S × Fin (κ.mult c))
  have hmem : ∀ c (t : ↥S) j, (π c (t.val, j)).1 ∈ S := by
    intro c t j
    by_contra hnot
    have hfix := hπ c (π c (t.val, j)).1 (π c (t.val, j)).2 hnot
    have hfix' : π c (π c (t.val, j)) = π c (t.val, j) := by
      simpa using hfix
    have heq := (π c).injective hfix'
    exact hnot ((congrArg Prod.fst heq).symm ▸ t.property)
  have hmem_inv : ∀ c (t : ↥S) j, ((π c)⁻¹ (t.val, j)).1 ∈ S := by
    intro c t j
    by_contra hnot
    have hfix := hπ c ((π c)⁻¹ (t.val, j)).1 ((π c)⁻¹ (t.val, j)).2 hnot
    have hfix' : π c ((π c)⁻¹ (t.val, j)) = (π c)⁻¹ (t.val, j) := by
      simpa using hfix
    simp at hfix'
    exact hnot ((congrArg Prod.fst hfix').symm ▸ t.property)
  let σ : G := fun c =>
    { toFun := fun ⟨t, j⟩ => ⟨⟨(π c (t.val, j)).1, hmem c t j⟩, (π c (t.val, j)).2⟩
      invFun := fun ⟨t, j⟩ => ⟨⟨((π c)⁻¹ (t.val, j)).1, hmem_inv c t j⟩, ((π c)⁻¹ (t.val, j)).2⟩
      left_inv := fun ⟨t, j⟩ => by ext <;> simp
      right_inv := fun ⟨t, j⟩ => by ext <;> simp }
  have hσ : blockPerm S σ = π := by
    funext c
    ext ⟨t, j⟩
    · by_cases ht : t ∈ S
      · simp [blockPerm, σ, ht]
      · simp [blockPerm, ht, hπ c t j ht]
    · by_cases ht : t ∈ S
      · simp [blockPerm, σ, ht]
      · simp [blockPerm, ht, hπ c t j ht]
  unfold cubicProject
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  rw [moveCubicWord_mul, ← hσ, blockPerm_mul]
  rfl

/-- Disjoint cover of a finset `A` by nonempty blocks. -/
inductive CubicCover [DecidableEq T] : Finset T → List (Finset T) → Prop
  | nil : CubicCover ∅ []
  | cons {S A : Finset T} {L : List (Finset T)} :
      S ⊆ A → S.Nonempty → CubicCover (A \ S) L → CubicCover A (S :: L)

/-- Existence of a surviving partition of `Fin p` into at most `r` nonempty blocks. -/
def CubicSurvives (f : CubicForm κ D (Fin p)) (r : ℕ) : Prop :=
  ∃ L, CubicCover univ L ∧ L.length ≤ r ∧ cubicProjections L f ≠ 0


end WordsAndForms

end SecantCubic
