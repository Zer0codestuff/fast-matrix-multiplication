import SecantThreshold.Compression
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Compression rank, integer rank loss, and three-set skew spaces

Unconditional Lean 4 proofs of Section 2 of
`three-factor-secant-endpoint-and-compression-rank`:
- Matrix space compression rank `n(L)` and maximum ordinary rank `c(L)`.
- Transpose invariance, left/right multiplication monotonicity, and GL invariance.
- Gram-trace bound (Eq. 4a) and strict row-prefix bound (Eq. 5).
- Pivot block reduction, Schur complement identities `RQ = 0` and `RPQ = 0`,
  and Derksen-Makam integer loss `n(L) <= 2 c(L) - 1` (Eq. 4b).
- Second unit of loss: rank-2 compression-3 row-span bound `<= 3`,
  rank-4 contradiction (`n(L) <= 6`), and `n(L) <= 2 c(L) - 2` for `c(L) >= 3`.
- Submodular coordinate reduction to `l x l` submatrices and principal
  submatrices of size `<= 2 l <= 8 a - 2` preserving three-set pair supports.
- Three-set skew optimization `N_a`: triangle lower bound `3 a <= N_a`,
  upper bounds `N_a <= 4 a - 1` and `N_a <= 4 a - 2` (`a >= 2`),
  and exact values `N_1 = 3`, `N_2 = 6`.
-/

noncomputable section
namespace SecantEndpoint
open Matrix Finset Module SecantThreshold
open scoped Classical ComplexOrder MatrixOrder

private theorem finrank_map_inj {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {f : V →ₗ[ℂ] W} (hf : Function.Injective f)
    (U : Submodule ℂ V) : finrank ℂ (U.map f) = finrank ℂ U :=
  (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

private theorem card_ne_add_one {α : Type} [Fintype α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  have h1 : Fintype.card {x : α // x = a} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨a, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
  have h2 : Fintype.card {x : α // x ≠ a} = Fintype.card α - Fintype.card {x : α // x = a} :=
    Fintype.card_subtype_compl (fun x : α => x = a)
  rw [h1] at h2
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  omega

private theorem exists_proj_of_isCompl {I : Type} [Fintype I]
    {U W : Submodule ℂ (I → ℂ)} (h : IsCompl U W) :
    ∃ p : (I → ℂ) →ₗ[ℂ] U, (∀ u : U, p u.val = u) ∧ LinearMap.ker p = W := by
  let f : U × W →ₗ[ℂ] (I → ℂ) := U.subtype.coprod W.subtype
  have hinj : Function.Injective f := by
    intro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ heq
    have hsub : (u₁ - u₂ : U).val = (w₂ - w₁ : W).val := by
      have h1 : u₁.val + w₁.val = u₂.val + w₂.val := heq
      ext i
      have hi := congrFun h1 i
      change u₁.val i - u₂.val i = w₂.val i - w₁.val i
      simp only [Pi.add_apply] at hi
      linear_combination hi
    have hmem : (u₁ - u₂ : U).val ∈ U ⊓ W := ⟨(u₁ - u₂).property, hsub ▸ (w₂ - w₁).property⟩
    rw [h.inf_eq_bot, Submodule.mem_bot] at hmem
    have hu : u₁ = u₂ := sub_eq_zero.mp (Subtype.ext hmem)
    have hw : w₁ = w₂ := (sub_eq_zero.mp (Subtype.ext (hsub.symm.trans hmem))).symm
    exact Prod.ext hu hw
  have hsurj : Function.Surjective f := by
    intro x
    have hx : x ∈ U ⊔ W := h.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), rfl⟩
  let e : (U × W) ≃ₗ[ℂ] (I → ℂ) := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  let p : (I → ℂ) →ₗ[ℂ] U := (LinearMap.fst ℂ U W).comp e.symm.toLinearMap
  refine ⟨p, ?_, ?_⟩
  · intro u
    have he : e (u, 0) = u.val := by change u.val + 0 = u.val; simp
    have hsym : e.symm u.val = (u, 0) := by rw [← he, e.symm_apply_apply]
    simp [p, hsym]
  · ext x
    constructor
    · intro hx
      have h1 : (e.symm x).1 = 0 := hx
      have hx_eq : x = e (e.symm x) := (e.apply_symm_apply x).symm
      rw [hx_eq]
      change (e.symm x).1.val + (e.symm x).2.val ∈ W
      rw [h1]
      simp [(e.symm x).2.property]
    · intro hx
      have he : e (0, ⟨x, hx⟩) = x := by change 0 + x = x; simp
      have hsym : e.symm x = (0, ⟨x, hx⟩) := e.symm_apply_eq.mpr he.symm
      change (e.symm x).1 = 0
      rw [hsym]

section BasicDefinitions
variable {I J E : Type} [Fintype I] [Fintype J]

/-- Matrix space spanned by a family of matrices. -/
def spanSpace (T : E → Matrix I J ℂ) : Submodule ℂ (Matrix I J ℂ) :=
  Submodule.span ℂ (Set.range T)

/-- Maximum ordinary rank `c(L)` of a complex matrix space `L`. -/
def maxRank (L : Submodule ℂ (Matrix I J ℂ)) : ℕ :=
  Nat.findGreatest (fun r => ∃ A ∈ L, A.rank = r) (Fintype.card J)

omit [Fintype I] in
theorem rank_le_maxRank {L : Submodule ℂ (Matrix I J ℂ)} {A : Matrix I J ℂ} (hA : A ∈ L) :
    A.rank ≤ maxRank L :=
  Nat.le_findGreatest A.rank_le_card_width ⟨A, hA, rfl⟩

omit [Fintype I] in
theorem exists_rank_eq_maxRank (L : Submodule ℂ (Matrix I J ℂ)) :
    ∃ A ∈ L, A.rank = maxRank L :=
  Nat.findGreatest_spec (P := fun r => ∃ A ∈ L, A.rank = r)
    (Nat.zero_le _) ⟨0, L.zero_mem, by simp⟩

omit [Fintype I] in
theorem maxRank_le_iff {L : Submodule ℂ (Matrix I J ℂ)} {r : ℕ} :
    maxRank L ≤ r ↔ ∀ A ∈ L, A.rank ≤ r := by
  constructor
  · intro h A hA
    exact (rank_le_maxRank hA).trans h
  · intro h
    obtain ⟨A, hA, hr⟩ := exists_rank_eq_maxRank L
    rw [← hr]
    exact h A hA

omit [Fintype I] in
theorem maxRank_mono {L₁ L₂ : Submodule ℂ (Matrix I J ℂ)} (h : L₁ ≤ L₂) :
    maxRank L₁ ≤ maxRank L₂ :=
  maxRank_le_iff.mpr fun _ hA => rank_le_maxRank (h hA)

omit [Fintype I] in
theorem maxRank_le_card_cols (L : Submodule ℂ (Matrix I J ℂ)) :
    maxRank L ≤ Fintype.card J :=
  maxRank_le_iff.mpr fun A _ => A.rank_le_card_width

theorem maxRank_le_card_rows (L : Submodule ℂ (Matrix I J ℂ)) :
    maxRank L ≤ Fintype.card I :=
  maxRank_le_iff.mpr fun A _ => A.rank_le_card_height

omit [Fintype I] in
theorem maxRank_eq_zero_iff (L : Submodule ℂ (Matrix I J ℂ)) :
    maxRank L = 0 ↔ L = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro A hA
    have hr : A.rank = 0 := Nat.eq_zero_of_le_zero (h ▸ rank_le_maxRank hA)
    have hrg : A.mulVecLin.range = ⊥ := by
      rw [← Submodule.finrank_eq_zero, finrank_range_mulVecLin]
      exact hr
    ext i j
    have hv : A *ᵥ Pi.single j (1 : ℂ) ∈ A.mulVecLin.range := ⟨Pi.single j 1, rfl⟩
    rw [hrg, Submodule.mem_bot] at hv
    simpa [mulVec_single] using congrFun hv i
  · rintro rfl
    apply Nat.eq_zero_of_le_zero
    rw [maxRank_le_iff]
    intro A hA
    rw [(Submodule.mem_bot ℂ).mp hA]
    simp

/-- Joint image `L U = sum_{A in L} A U`. -/
def imageSubspace (L : Submodule ℂ (Matrix I J ℂ)) (U : Submodule ℂ (J → ℂ)) :
    Submodule ℂ (I → ℂ) :=
  ⨆ A : L, Submodule.map A.val.mulVecLin U

omit [Fintype I] in
theorem mulVec_mem_imageSubspace {L : Submodule ℂ (Matrix I J ℂ)} {U : Submodule ℂ (J → ℂ)}
    {A : Matrix I J ℂ} (hA : A ∈ L) {u : J → ℂ} (hu : u ∈ U) :
    A *ᵥ u ∈ imageSubspace L U :=
  Submodule.mem_iSup_of_mem ⟨A, hA⟩ ⟨u, hu, rfl⟩

omit [Fintype I] in
theorem imageSubspace_le_iff {L : Submodule ℂ (Matrix I J ℂ)} {U : Submodule ℂ (J → ℂ)}
    {W : Submodule ℂ (I → ℂ)} :
    imageSubspace L U ≤ W ↔ ∀ A ∈ L, ∀ u ∈ U, A *ᵥ u ∈ W := by
  constructor
  · intro h A hA u hu
    exact h (mulVec_mem_imageSubspace hA hu)
  · intro h
    refine iSup_le fun ⟨A, hA⟩ => ?_
    rintro _ ⟨u, hu, rfl⟩
    exact h A hA u hu

omit [Fintype I] in
theorem imageSubspace_mono_left {L₁ L₂ : Submodule ℂ (Matrix I J ℂ)} (h : L₁ ≤ L₂)
    (U : Submodule ℂ (J → ℂ)) :
    imageSubspace L₁ U ≤ imageSubspace L₂ U :=
  imageSubspace_le_iff.mpr fun _ hA _ hu => mulVec_mem_imageSubspace (h hA) hu

omit [Fintype I] in
theorem imageSubspace_mono_right (L : Submodule ℂ (Matrix I J ℂ))
    {U₁ U₂ : Submodule ℂ (J → ℂ)} (h : U₁ ≤ U₂) :
    imageSubspace L U₁ ≤ imageSubspace L U₂ :=
  imageSubspace_le_iff.mpr fun _ hA _ hu => mulVec_mem_imageSubspace hA (h hu)

omit [Fintype I] in
theorem imageSubspace_bot (L : Submodule ℂ (Matrix I J ℂ)) :
    imageSubspace L ⊥ = ⊥ := by
  rw [eq_bot_iff, imageSubspace_le_iff]
  intro A _ u hu
  rw [(Submodule.mem_bot ℂ).mp hu, mulVec_zero]
  exact Submodule.zero_mem _

omit [Fintype I] in
theorem imageSubspace_sup (L : Submodule ℂ (Matrix I J ℂ)) (U W : Submodule ℂ (J → ℂ)) :
    imageSubspace L (U ⊔ W) = imageSubspace L U ⊔ imageSubspace L W := by
  apply le_antisymm
  · rw [imageSubspace_le_iff]
    intro A hA x hx
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    rw [mulVec_add]
    exact Submodule.add_mem_sup (mulVec_mem_imageSubspace hA hu)
      (mulVec_mem_imageSubspace hA hw)
  · exact sup_le (imageSubspace_mono_right L le_sup_left)
      (imageSubspace_mono_right L le_sup_right)

omit [Fintype I] in
theorem imageSubspace_inf_le (L : Submodule ℂ (Matrix I J ℂ)) (U W : Submodule ℂ (J → ℂ)) :
    imageSubspace L (U ⊓ W) ≤ imageSubspace L U ⊓ imageSubspace L W :=
  le_inf (imageSubspace_mono_right L inf_le_left) (imageSubspace_mono_right L inf_le_right)

/-- Compression cost `codim_E U + dim (L U)` of a source subspace `U`. -/
def compressionCost (L : Submodule ℂ (Matrix I J ℂ)) (U : Submodule ℂ (J → ℂ)) : ℕ :=
  (Fintype.card J - finrank ℂ U) + finrank ℂ (imageSubspace L U)

/-- Compression rank `n(L) = min_U (codim U + dim (L U))`. -/
def compressionRank (L : Submodule ℂ (Matrix I J ℂ)) : ℕ :=
  sInf (Set.range (compressionCost L))

omit [Fintype I] in
theorem compressionRank_le (L : Submodule ℂ (Matrix I J ℂ)) (U : Submodule ℂ (J → ℂ)) :
    compressionRank L ≤ compressionCost L U :=
  Nat.sInf_le ⟨U, rfl⟩

omit [Fintype I] in
theorem exists_compressionRank_eq (L : Submodule ℂ (Matrix I J ℂ)) :
    ∃ U : Submodule ℂ (J → ℂ), compressionCost L U = compressionRank L :=
  Nat.sInf_mem (s := Set.range (compressionCost L)) ⟨compressionCost L ⊥, ⊥, rfl⟩

omit [Fintype I] in
theorem compressionRank_le_card_cols (L : Submodule ℂ (Matrix I J ℂ)) :
    compressionRank L ≤ Fintype.card J := by
  have h := compressionRank_le L ⊥
  rw [compressionCost, imageSubspace_bot] at h
  simpa using h

theorem compressionRank_le_card_rows (L : Submodule ℂ (Matrix I J ℂ)) :
    compressionRank L ≤ Fintype.card I := by
  have h := compressionRank_le L ⊤
  have ht : finrank ℂ (⊤ : Submodule ℂ (J → ℂ)) = Fintype.card J := by
    rw [finrank_top, Module.finrank_pi]
  have hi : finrank ℂ (imageSubspace L ⊤) ≤ Fintype.card I := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (imageSubspace L ⊤)
  unfold compressionCost at h
  omega

theorem compressionRank_mono {L₁ L₂ : Submodule ℂ (Matrix I J ℂ)} (h : L₁ ≤ L₂) :
    compressionRank L₁ ≤ compressionRank L₂ := by
  obtain ⟨U, hU⟩ := exists_compressionRank_eq L₂
  rw [← hU]
  refine (compressionRank_le L₁ U).trans ?_
  unfold compressionCost
  exact Nat.add_le_add_left (Submodule.finrank_mono (imageSubspace_mono_left h U)) _

theorem rank_le_compressionCost {L : Submodule ℂ (Matrix I J ℂ)} {A : Matrix I J ℂ}
    (hA : A ∈ L) (U : Submodule ℂ (J → ℂ)) :
    A.rank ≤ compressionCost L U := by
  have h1 : finrank ℂ (Submodule.map A.mulVecLin U) ≤ finrank ℂ (imageSubspace L U) :=
    Submodule.finrank_mono (le_iSup (fun B : L => Submodule.map B.val.mulVecLin U) ⟨A, hA⟩)
  let q := Submodule.mkQ (Submodule.map A.mulVecLin U)
  let f : (J → ℂ) →ₗ[ℂ] (I → ℂ) ⧸ Submodule.map A.mulVecLin U := q.comp A.mulVecLin
  have hu : U ≤ LinearMap.ker f := by
    intro u hu
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨u, hu, rfl⟩
  have hker := Submodule.finrank_mono hu
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_pi] at hnull
  have hrg : LinearMap.range f = Submodule.map q (LinearMap.range A.mulVecLin) := by
    rw [LinearMap.range_comp]
  have hq : finrank ℂ (LinearMap.range A.mulVecLin) ≤
      finrank ℂ (LinearMap.range f) + finrank ℂ (Submodule.map A.mulVecLin U) := by
    have hsub := LinearMap.finrank_range_add_finrank_ker (q.comp (LinearMap.range A.mulVecLin).subtype)
    have hkr : finrank ℂ (LinearMap.ker (q.comp (LinearMap.range A.mulVecLin).subtype)) ≤
        finrank ℂ (Submodule.map A.mulVecLin U) := by
      let g := (LinearMap.range A.mulVecLin).subtype.domRestrict
        (LinearMap.ker (q.comp (LinearMap.range A.mulVecLin).subtype))
      have hg_inj : Function.Injective g := fun x y hxy =>
        Subtype.ext (Subtype.val_injective hxy)
      have hg_le : LinearMap.range g ≤ Submodule.map A.mulVecLin U := by
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        simpa [g, q, LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hx
      have hfin := LinearMap.finrank_range_of_inj hg_inj
      rw [← hfin]
      exact Submodule.finrank_mono hg_le
    have hrg2 : LinearMap.range (q.comp (LinearMap.range A.mulVecLin).subtype) = LinearMap.range f := by
      rw [hrg]
      ext z
      simp [Submodule.mem_map]
    rw [hrg2] at hsub
    omega
  rw [finrank_range_mulVecLin] at hq
  have hUle : finrank ℂ U ≤ Fintype.card J := by
    simpa [Module.finrank_pi] using Submodule.finrank_le U
  unfold compressionCost
  omega

theorem maxRank_le_compressionRank (L : Submodule ℂ (Matrix I J ℂ)) :
    maxRank L ≤ compressionRank L := by
  obtain ⟨A, hA, hr⟩ := exists_rank_eq_maxRank L
  obtain ⟨U, hU⟩ := exists_compressionRank_eq L
  rw [← hr, ← hU]
  exact rank_le_compressionCost hA U

theorem compressionRank_eq_zero_iff (L : Submodule ℂ (Matrix I J ℂ)) :
    compressionRank L = 0 ↔ L = ⊥ := by
  constructor
  · intro h
    rw [← maxRank_eq_zero_iff]
    exact Nat.eq_zero_of_le_zero (h ▸ maxRank_le_compressionRank L)
  · rintro rfl
    apply Nat.eq_zero_of_le_zero
    have h := compressionRank_le (⊥ : Submodule ℂ (Matrix I J ℂ)) ⊤
    have ht : finrank ℂ (⊤ : Submodule ℂ (J → ℂ)) = Fintype.card J := by
      rw [finrank_top, Module.finrank_pi]
    have hi : imageSubspace (⊥ : Submodule ℂ (Matrix I J ℂ)) ⊤ = ⊥ := by
      rw [eq_bot_iff, imageSubspace_le_iff]
      intro A hA u _
      rw [(Submodule.mem_bot ℂ).mp hA, zero_mulVec]
      exact Submodule.zero_mem _
    rw [compressionCost, ht, hi] at h
    simpa using h

end BasicDefinitions

section TransposeAndTransform
variable {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

/-- Linear map sending `A` to `Aᵀ`. -/
def transposeLM : Matrix I J ℂ →ₗ[ℂ] Matrix J I ℂ where
  toFun := Matrix.transpose
  map_add' := fun _ _ => Matrix.transpose_add _ _
  map_smul' := fun _ _ => Matrix.transpose_smul _ _

/-- Transposed matrix space `Lᵀ`. -/
def transposeSpace (L : Submodule ℂ (Matrix I J ℂ)) : Submodule ℂ (Matrix J I ℂ) :=
  L.map transposeLM

omit [Fintype I] [Fintype J] in
theorem mem_transposeSpace {L : Submodule ℂ (Matrix I J ℂ)} {B : Matrix J I ℂ} :
    B ∈ transposeSpace L ↔ Bᵀ ∈ L := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    simpa [transposeLM] using hA
  · intro h
    exact ⟨Bᵀ, h, by simp [transposeLM]⟩

omit [Fintype I] [Fintype J] in
theorem transposeSpace_transposeSpace (L : Submodule ℂ (Matrix I J ℂ)) :
    transposeSpace (transposeSpace L) = L := by
  ext A
  simp [mem_transposeSpace]

theorem maxRank_transpose (L : Submodule ℂ (Matrix I J ℂ)) :
    maxRank (transposeSpace L) = maxRank L := by
  apply le_antisymm
  · rw [maxRank_le_iff]
    intro B hB
    rw [← rank_transpose]
    exact rank_le_maxRank (mem_transposeSpace.mp hB)
  · rw [maxRank_le_iff]
    intro A hA
    rw [← rank_transpose]
    exact rank_le_maxRank (mem_transposeSpace.mpr (by simpa using hA))

/-- Bilinear annihilator `{y | forall v in V, dotProduct y v = 0}`. -/
def dotAnnihilator (V : Submodule ℂ (I → ℂ)) : Submodule ℂ (I → ℂ) where
  carrier := {y | ∀ v ∈ V, dotProduct y v = 0}
  add_mem' := fun hy hz v hv => by rw [add_dotProduct, hy v hv, hz v hv, add_zero]
  zero_mem' := fun _ _ => zero_dotProduct _
  smul_mem' := fun c _ hy v hv => by rw [smul_dotProduct, hy v hv, smul_eq_mul, mul_zero]

private def dotPairing : (I → ℂ) →ₗ[ℂ] Module.Dual ℂ (I → ℂ) where
  toFun y := {
    toFun := fun v => dotProduct y v
    map_add' := fun u v => dotProduct_add y u v
    map_smul' := fun c v => by rw [dotProduct_smul, RingHom.id_apply]
  }
  map_add' := fun x y => LinearMap.ext fun v => add_dotProduct x y v
  map_smul' := fun c x => LinearMap.ext fun v => by
    change dotProduct (c • x) v = c * dotProduct x v
    rw [smul_dotProduct, smul_eq_mul]

private theorem dotPairing_bijective : Function.Bijective (dotPairing (I := I)) := by
  have hinj : Function.Injective (dotPairing (I := I)) := by
    intro x y hxy
    ext i
    have hi := LinearMap.congr_fun hxy (Pi.single i (1 : ℂ))
    change dotProduct x (Pi.single i 1) = dotProduct y (Pi.single i 1) at hi
    simpa [dotProduct_single] using hi
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).mp hinj⟩

theorem finrank_dotAnnihilator_add (V : Submodule ℂ (I → ℂ)) :
    finrank ℂ (dotAnnihilator V) + finrank ℂ V = Fintype.card I := by
  let f : (I → ℂ) →ₗ[ℂ] Module.Dual ℂ V := {
    toFun := fun y => (dotPairing y).comp V.subtype
    map_add' := fun x y => by ext ⟨v, hv⟩; simp [map_add]
    map_smul' := fun c x => by ext ⟨v, hv⟩; simp [map_smul]
  }
  have hker : LinearMap.ker f = dotAnnihilator V := by
    ext y
    simp only [LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.ext_iff,
      LinearMap.comp_apply, LinearMap.zero_apply]
    constructor
    · intro h v hv
      exact h ⟨v, hv⟩
    · intro h ⟨v, hv⟩
      exact h v hv
  have hsurj : Function.Surjective f := by
    intro φ
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
    obtain ⟨pV, hpV_fix, _⟩ := exists_proj_of_isCompl hW
    let ψ : Module.Dual ℂ (I → ℂ) := φ.comp pV
    obtain ⟨y, hy⟩ := dotPairing_bijective.2 ψ
    refine ⟨y, ?_⟩
    ext ⟨v, hv⟩
    change (dotPairing y) v = φ ⟨v, hv⟩
    rw [hy]
    simp [ψ, hpV_fix ⟨v, hv⟩]
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
    Module.finrank_pi, add_comm] at hnull
  exact hnull

private theorem compressionRank_transpose_le (L : Submodule ℂ (Matrix I J ℂ)) :
    compressionRank (transposeSpace L) ≤ compressionRank L := by
  obtain ⟨U, hU⟩ := exists_compressionRank_eq L
  set V := imageSubspace L U
  set W := dotAnnihilator V
  have him : imageSubspace (transposeSpace L) W ≤ dotAnnihilator U := by
    rw [imageSubspace_le_iff]
    intro B hB w hw u hu
    rw [mem_transposeSpace] at hB
    have hmem : Bᵀ *ᵥ u ∈ V := mulVec_mem_imageSubspace hB hu
    have h0 : dotProduct w (Bᵀ *ᵥ u) = 0 := hw _ hmem
    rw [dotProduct_mulVec, vecMul_transpose] at h0
    exact h0
  have hW : finrank ℂ W + finrank ℂ V = Fintype.card I := finrank_dotAnnihilator_add V
  have hUann := finrank_dotAnnihilator_add U
  have hdim := Submodule.finrank_mono him
  have hcost : compressionCost (transposeSpace L) W ≤ compressionCost L U := by
    unfold compressionCost
    change (Fintype.card I - finrank ℂ W) + finrank ℂ (imageSubspace (transposeSpace L) W) ≤
      (Fintype.card J - finrank ℂ U) + finrank ℂ V
    have h1 : Fintype.card I - finrank ℂ W = finrank ℂ V := by omega
    have h2 : Fintype.card J - finrank ℂ U = finrank ℂ (dotAnnihilator U) := by omega
    omega
  exact (compressionRank_le _ W).trans (hcost.trans_eq hU)

theorem compressionRank_transpose (L : Submodule ℂ (Matrix I J ℂ)) :
    compressionRank (transposeSpace L) = compressionRank L := by
  apply le_antisymm (compressionRank_transpose_le L)
  simpa [transposeSpace_transposeSpace] using compressionRank_transpose_le (transposeSpace L)

/-- Linear map `A ↦ P * A * Q`. -/
def mulLM (P : Matrix I' I ℂ) (Q : Matrix J J' ℂ) : Matrix I J ℂ →ₗ[ℂ] Matrix I' J' ℂ where
  toFun A := P * A * Q
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Left/right linear image `P * L * Q`. -/
def mulSpace (P : Matrix I' I ℂ) (L : Submodule ℂ (Matrix I J ℂ)) (Q : Matrix J J' ℂ) :
    Submodule ℂ (Matrix I' J' ℂ) :=
  L.map (mulLM P Q)

omit [Fintype I'] in
theorem maxRank_mulSpace_le (P : Matrix I' I ℂ) (L : Submodule ℂ (Matrix I J ℂ))
    (Q : Matrix J J' ℂ) :
    maxRank (mulSpace P L Q) ≤ maxRank L := by
  rw [maxRank_le_iff]
  rintro _ ⟨A, hA, rfl⟩
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_le_maxRank hA))

omit [Fintype I'] in
theorem compressionRank_mulSpace_le (P : Matrix I' I ℂ) (L : Submodule ℂ (Matrix I J ℂ))
    (Q : Matrix J J' ℂ) :
    compressionRank (mulSpace P L Q) ≤ compressionRank L := by
  obtain ⟨U, hU⟩ := exists_compressionRank_eq L
  let U' : Submodule ℂ (J' → ℂ) := U.comap Q.mulVecLin
  let f := (Submodule.mkQ U).comp Q.mulVecLin
  have hker : LinearMap.ker f = U' := by
    ext x
    simp [f, U', LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, Module.finrank_pi] at hnull
  have hqfin : finrank ℂ (LinearMap.range f) ≤ Fintype.card J - finrank ℂ U := by
    have hle := Submodule.finrank_le (LinearMap.range f)
    have hquot := Submodule.finrank_quotient_add_finrank U
    rw [Module.finrank_pi] at hquot
    omega
  have him : imageSubspace (mulSpace P L Q) U' ≤ (imageSubspace L U).map P.mulVecLin := by
    rw [imageSubspace_le_iff]
    rintro _ ⟨A, hA, rfl⟩ u hu
    change (P * A * Q) *ᵥ u ∈ _
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    exact ⟨A *ᵥ (Q *ᵥ u), mulVec_mem_imageSubspace hA hu, rfl⟩
  have hdim : finrank ℂ (imageSubspace (mulSpace P L Q) U') ≤ finrank ℂ (imageSubspace L U) :=
    (Submodule.finrank_mono him).trans (Submodule.finrank_map_le _ _)
  have hcost : compressionCost (mulSpace P L Q) U' ≤ compressionCost L U := by
    unfold compressionCost
    omega
  exact (compressionRank_le _ U').trans (hcost.trans_eq hU)

theorem mulSpace_mulSpace {I'' J'' : Type} [Fintype I''] [Fintype J'']
    (P' : Matrix I'' I' ℂ) (P : Matrix I' I ℂ) (L : Submodule ℂ (Matrix I J ℂ))
    (Q : Matrix J J' ℂ) (Q' : Matrix J' J'' ℂ) :
    mulSpace P' (mulSpace P L Q) Q' = mulSpace (P' * P) L (Q * Q') := by
  ext B
  simp only [mulSpace, Submodule.mem_map, mulLM, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, by simp [Matrix.mul_assoc]⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨P * A * Q, ⟨A, hA, rfl⟩, by simp [Matrix.mul_assoc]⟩

theorem mulSpace_one_one [DecidableEq I] [DecidableEq J] (L : Submodule ℂ (Matrix I J ℂ)) :
    mulSpace (1 : Matrix I I ℂ) L (1 : Matrix J J ℂ) = L := by
  ext B
  simp [mulSpace, mulLM]

theorem maxRank_mulSpace_units [DecidableEq I] [DecidableEq J]
    (P : (Matrix I I ℂ)ˣ) (L : Submodule ℂ (Matrix I J ℂ)) (Q : (Matrix J J ℂ)ˣ) :
    maxRank (mulSpace P.val L Q.val) = maxRank L := by
  apply le_antisymm (maxRank_mulSpace_le _ _ _)
  have h := maxRank_mulSpace_le (↑P⁻¹ : Matrix I I ℂ) (mulSpace P.val L Q.val) (↑Q⁻¹ : Matrix J J ℂ)
  rwa [mulSpace_mulSpace, Units.inv_mul, Units.mul_inv, mulSpace_one_one] at h

theorem compressionRank_mulSpace_units [DecidableEq I] [DecidableEq J]
    (P : (Matrix I I ℂ)ˣ) (L : Submodule ℂ (Matrix I J ℂ)) (Q : (Matrix J J ℂ)ˣ) :
    compressionRank (mulSpace P.val L Q.val) = compressionRank L := by
  apply le_antisymm (compressionRank_mulSpace_le _ _ _)
  have h := compressionRank_mulSpace_le (↑P⁻¹ : Matrix I I ℂ) (mulSpace P.val L Q.val)
    (↑Q⁻¹ : Matrix J J ℂ)
  rwa [mulSpace_mulSpace, Units.inv_mul, Units.mul_inv, mulSpace_one_one] at h

/-- Linear map `A ↦ A.submatrix r c`. -/
def submatrixLM (r : I' → I) (c : J' → J) : Matrix I J ℂ →ₗ[ℂ] Matrix I' J' ℂ where
  toFun A := A.submatrix r c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Submatrix space `{A.submatrix r c | A ∈ L}`. -/
def submatrixSpace (L : Submodule ℂ (Matrix I J ℂ)) (r : I' → I) (c : J' → J) :
    Submodule ℂ (Matrix I' J' ℂ) :=
  L.map (submatrixLM r c)

omit [Fintype I'] [Fintype J'] in
private theorem submatrix_eq_mul (A : Matrix I J ℂ) (r : I' → I) (c : J' → J) :
    A.submatrix r c =
      (Matrix.of fun i' i => if r i' = i then (1 : ℂ) else 0) * A *
      (Matrix.of fun j j' => if j = c j' then (1 : ℂ) else 0) := by
  ext i' j'
  simp [Matrix.mul_apply, ite_mul, mul_ite]

omit [Fintype I'] [Fintype J'] in
theorem submatrixSpace_eq_mulSpace (L : Submodule ℂ (Matrix I J ℂ)) (r : I' → I) (c : J' → J) :
    submatrixSpace L r c =
      mulSpace (Matrix.of fun i' i => if r i' = i then (1 : ℂ) else 0) L
        (Matrix.of fun j j' => if j = c j' then (1 : ℂ) else 0) := by
  ext B
  simp only [submatrixSpace, mulSpace, Submodule.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, hA, (submatrix_eq_mul A r c).symm⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, hA, submatrix_eq_mul A r c⟩

omit [Fintype I'] in
theorem maxRank_submatrixSpace_le (L : Submodule ℂ (Matrix I J ℂ)) (r : I' → I) (c : J' → J) :
    maxRank (submatrixSpace L r c) ≤ maxRank L := by
  rw [submatrixSpace_eq_mulSpace]
  exact maxRank_mulSpace_le _ _ _

omit [Fintype I'] in
theorem compressionRank_submatrixSpace_le (L : Submodule ℂ (Matrix I J ℂ))
    (r : I' → I) (c : J' → J) :
    compressionRank (submatrixSpace L r c) ≤ compressionRank L := by
  rw [submatrixSpace_eq_mulSpace]
  exact compressionRank_mulSpace_le _ _ _

omit [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] in
theorem submatrixSpace_comp {I'' J'' : Type}
    (L : Submodule ℂ (Matrix I J ℂ)) (r : I' → I) (c : J' → J)
    (r' : I'' → I') (c' : J'' → J') :
    submatrixSpace (submatrixSpace L r c) r' c' = submatrixSpace L (r ∘ r') (c ∘ c') := by
  ext B
  simp only [submatrixSpace, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A.submatrix r c, ⟨A, hA, rfl⟩, rfl⟩

theorem maxRank_submatrixSpace_equiv (L : Submodule ℂ (Matrix I J ℂ))
    (r : I' ≃ I) (c : J' ≃ J) :
    maxRank (submatrixSpace L r c) = maxRank L := by
  apply le_antisymm (maxRank_submatrixSpace_le _ _ _)
  have h := maxRank_submatrixSpace_le (submatrixSpace L r c) r.symm c.symm
  rw [submatrixSpace_comp] at h
  have hid : submatrixSpace L (r ∘ r.symm) (c ∘ c.symm) = L := by
    ext B
    simp [submatrixSpace, submatrixLM]
  rwa [hid] at h

theorem compressionRank_submatrixSpace_equiv (L : Submodule ℂ (Matrix I J ℂ))
    (r : I' ≃ I) (c : J' ≃ J) :
    compressionRank (submatrixSpace L r c) = compressionRank L := by
  apply le_antisymm (compressionRank_submatrixSpace_le _ _ _)
  have h := compressionRank_submatrixSpace_le (submatrixSpace L r c) r.symm c.symm
  rw [submatrixSpace_comp] at h
  have hid : submatrixSpace L (r ∘ r.symm) (c ∘ c.symm) = L := by
    ext B
    simp [submatrixSpace, submatrixLM]
  rwa [hid] at h

end TransposeAndTransform

section GramTraceBound
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

/-- Orthogonal projection matrix onto any subspace `V <= (I -> C)`. -/
theorem subspace_projection [DecidableEq I] (V : Submodule ℂ (I → ℂ)) :
    ∃ P : Matrix I I ℂ, Pᴴ = P ∧ P * P = P ∧ P.trace = finrank ℂ V ∧
      (∀ v ∈ V, P *ᵥ v = v) ∧ (∀ x : I → ℂ, P *ᵥ x ∈ V) := by
  let k := finrank ℂ V
  let b := Module.finBasis ℂ V
  let C : Matrix I (Fin k) ℂ := Matrix.of fun i j => (b j : I → ℂ) i
  have hcol_eq : C.col = fun j : Fin k => (b j : I → ℂ) := by
    funext j i; rfl
  have hcol_ind : LinearIndependent ℂ C.col := by
    rw [hcol_eq]
    exact b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hrg : C.mulVecLin.range = V := by
    rw [range_mulVecLin, hcol_eq]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (b j).property
    · intro v hv
      have hrep := b.sum_repr ⟨v, hv⟩
      have hv_eq : v = ∑ j : Fin k, b.repr ⟨v, hv⟩ j • (b j : I → ℂ) := by
        have h1 := congrArg Subtype.val hrep.symm
        change v = (∑ j : Fin k, b.repr ⟨v, hv⟩ j • b j : V).val at h1
        rw [Submodule.coe_sum] at h1
        exact h1
      rw [hv_eq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let G := Cᴴ * C
  have rg : G.rank = Fintype.card (Fin k) := by
    rw [show G = Cᴴ * C from rfl, rank_conjTranspose_mul_self, ← finrank_span_range_col]
    exact finrank_span_eq_card hcol_ind
  have unit : IsUnit G.det :=
    (G.isUnit_iff_isUnit_det).mp (mulVec_surjective_iff_isUnit.mp
      (mulVec_surjective_iff_rank_eq_card.mpr rg))
  let P := C * G⁻¹ * Cᴴ
  have pc : P * C = C := by
    unfold P
    rw [Matrix.mul_assoc, show Cᴴ * C = G from rfl,
      Matrix.mul_assoc, nonsing_inv_mul _ unit, Matrix.mul_one]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · have gg : Gᴴ = G := by simp [G]
    simp [P, conjTranspose_nonsing_inv, gg, Matrix.mul_assoc]
  · change P * (C * G⁻¹ * Cᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pc]
  · unfold P
    rw [trace_mul_cycle, show Cᴴ * C = G from rfl, mul_nonsing_inv _ unit, trace_one,
      Fintype.card_fin]
  · intro v hv
    rw [← hrg] at hv
    obtain ⟨w, rfl⟩ := hv
    rw [mulVecLin_apply, mulVec_mulVec, pc]
  · intro x
    rw [← hrg]
    refine ⟨(G⁻¹ * Cᴴ) *ᵥ x, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc]

private theorem trace_cap_proj [DecidableEq I] (D P : Matrix I I ℂ) {m : ℝ}
    (hd : D ≤ (m : ℂ) • (1 : Matrix I I ℂ)) (hP : Pᴴ = P) (hPP : P * P = P) :
    (P * D).trace ≤ (m : ℂ) * P.trace := by
  have hi := ((Matrix.le_iff.mp hd).mul_mul_conjTranspose_same P).trace_nonneg
  rw [hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPP,
    trace_sub, trace_smul, smul_eq_mul, trace_mul_cycle, hPP, sub_nonneg] at hi
  exact hi

private theorem frobenius_split_proj [DecidableEq I] [DecidableEq J] (P : Matrix I I ℂ)
    (Q : Matrix J J ℂ) (hp : Pᴴ = P) (hp2 : P * P = P) (hq : Qᴴ = Q) (hq2 : Q * Q = Q)
    (B : Matrix I J ℂ) (h : (1 - P) * B * (1 - Q) = 0) :
    (B * Bᴴ).trace ≤ (P * (B * Bᴴ)).trace + (Q * (Bᴴ * B)).trace := by
  have hi := (posSemidef_conjTranspose_mul_self (P * B * Q)ᴴ).trace_nonneg
  rw [conjTranspose_conjTranspose] at hi
  rw [conjTranspose_mul, conjTranspose_mul, hp, hq, ← Matrix.mul_assoc (P * B * Q) Q,
    Matrix.mul_assoc _ Q Q, hq2, ← Matrix.mul_assoc _ Bᴴ, trace_mul_cycle,
    ← Matrix.mul_assoc P (P * B) Q, ← Matrix.mul_assoc P P B, hp2] at hi
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at h
  have he : B = P * B + B * Q - P * B * Q := by
    rw [sub_eq_zero] at h
    exact (sub_eq_iff_eq_add.mp h).trans (by abel)
  have et := congrArg (fun T => (T * Bᴴ).trace) he
  rw [Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, Matrix.mul_assoc P B Bᴴ,
    trace_mul_cycle B Q Bᴴ, trace_mul_comm (Bᴴ * B) Q] at et
  exact et.le.trans (sub_le_self _ hi)

/-- Equation (4a): Gram-trace bound `sum ||T_j||_F^2 <= m * n(L)`. -/
theorem gram_trace_le_compressionRank [DecidableEq I] [DecidableEq J]
    (T : E → Matrix I J ℂ) (m : ℝ)
    (hl : ∑ j, T j * (T j)ᴴ ≤ (m : ℂ) • (1 : Matrix I I ℂ))
    (hr : ∑ j, (T j)ᴴ * T j ≤ (m : ℂ) • (1 : Matrix J J ℂ)) :
    (∑ j, T j * (T j)ᴴ).trace.re ≤ m * (compressionRank (spanSpace T) : ℝ) := by
  obtain ⟨U, hU⟩ := exists_compressionRank_eq (spanSpace T)
  let V := imageSubspace (spanSpace T) U
  obtain ⟨P, hPh, hPP, hPtr, hPfix, _⟩ := subspace_projection V
  obtain ⟨Qu, hQuh, hQu2, hQutr, _, hQumem⟩ := subspace_projection U
  let Q := (1 : Matrix J J ℂ) - Qu
  have hQh : Qᴴ = Q := by simp [Q, hQuh]
  have hQQ : Q * Q = Q := by
    simp [Q, Matrix.mul_sub, Matrix.sub_mul, hQu2]
  have hQtr : Q.trace = ((Fintype.card J - finrank ℂ U : ℕ) : ℂ) := by
    have hUle : finrank ℂ U ≤ Fintype.card J := by
      simpa [Module.finrank_pi] using Submodule.finrank_le U
    rw [show Q = 1 - Qu from rfl, trace_sub, trace_one, hQutr, Nat.cast_sub hUle]
  have hc (j : E) : (1 - P) * T j * (1 - Q) = 0 := by
    have h1Q : (1 : Matrix J J ℂ) - Q = Qu := by simp [Q]
    rw [h1Q]
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    have hTmem : T j ∈ spanSpace T := Submodule.subset_span (Set.mem_range_self j)
    have hmem : T j *ᵥ (Qu *ᵥ Pi.single k 1) ∈ V :=
      mulVec_mem_imageSubspace hTmem (hQumem _)
    rw [sub_mulVec, one_mulVec, hPfix _ hmem, sub_self]
  have hi := sum_le_sum (s := univ) (fun j _ =>
    frobenius_split_proj P Q hPh hPP hQh hQQ (T j) (hc j))
  rw [sum_add_distrib, ← trace_sum, ← trace_sum, ← trace_sum, ← Matrix.mul_sum,
    ← Matrix.mul_sum] at hi
  have le := hi.trans (add_le_add (trace_cap_proj _ _ hl hPh hPP) (trace_cap_proj _ _ hr hQh hQQ))
  rw [hPtr, hQtr, ← mul_add, ← Nat.cast_add, add_comm (finrank ℂ V),
    show (Fintype.card J - finrank ℂ U) + finrank ℂ V = compressionRank (spanSpace T) from hU] at le
  have hre := (Complex.le_def.mp le).1
  simpa [Complex.mul_re] using hre

/-- Strict row-prefix compression-rank bound (left inequality of Eq. 5). -/
theorem prefix_compressionRank_le [DecidableEq I]
    (S : E → Matrix I I ℂ) (m : ℝ) (hm : 0 < m)
    (hs : ∀ j, (S j)ᵀ = -S j)
    (hd : density S ≤ (m : ℂ) • (1 : Matrix I I ℂ))
    (s : Finset I)
    (hstrict : ((s.card : ℝ) - 1) * m < ∑ i ∈ s, ((density S) i i).re) :
    s.card ≤ compressionRank (submatrixSpace (spanSpace S) (fun i : s => i.val) id) := by
  let T (j : E) : Matrix s I ℂ := restrictRows (S j) s
  have hleft : ∑ j, T j * (T j)ᴴ = (density S).submatrix (fun i : s => i.val) (fun i : s => i.val) := by
    ext i k
    simp [density, T, restrictRows, Matrix.sum_apply, Matrix.mul_apply]
  have hl : ∑ j, T j * (T j)ᴴ ≤ (m : ℂ) • (1 : Matrix s s ℂ) := by
    rw [hleft, Matrix.le_iff]
    have h := (Matrix.le_iff.mp hd).submatrix (fun i : s => i.val)
    have hone : ((m : ℂ) • (1 : Matrix I I ℂ)).submatrix (fun i : s => i.val) (fun i : s => i.val) =
        (m : ℂ) • (1 : Matrix s s ℂ) := by
      ext i k; simp [Matrix.one_apply]
    rwa [← hone]
  have hright (B : Matrix I I ℂ) : (restrictRows B s)ᴴ * restrictRows B s ≤ Bᴴ * B := by
    have eq : Bᴴ * B - (restrictRows B s)ᴴ * restrictRows B s =
        (restrictRows B sᶜ)ᴴ * restrictRows B sᶜ := by
      ext i k
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_iff_eq_add,
        add_comm, ← sum_add_sum_compl s (fun a => Bᴴ i a * B a k)]
      simp only [restrictRows, conjTranspose_apply, submatrix_apply, id_eq]
      rw [← sum_attach s, ← sum_attach sᶜ]
      rfl
    rw [Matrix.le_iff, eq]
    exact posSemidef_conjTranspose_mul_self _
  have hr : ∑ j, (T j)ᴴ * T j ≤ (m : ℂ) • (1 : Matrix I I ℂ) :=
    (sum_le_sum (s := univ) (fun j _ => hright (S j))).trans (skew_dual_cap S m hs hd)
  have hgt := gram_trace_le_compressionRank T m hl hr
  rw [hleft, Matrix.trace, Complex.re_sum] at hgt
  simp only [Matrix.diag_apply, submatrix_apply] at hgt
  have hsum : (∑ i : s, ((density S) i.val i.val).re) = ∑ i ∈ s, ((density S) i i).re := by
    rw [← sum_attach s]
    rfl
  rw [hsum] at hgt
  have hsp : spanSpace T ≤ submatrixSpace (spanSpace S) (fun i : s => i.val) id := by
    rw [spanSpace, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨S j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  have hcr := compressionRank_mono hsp
  have hlt : ((s.card : ℝ) - 1) * m < m * (compressionRank (spanSpace T) : ℝ) :=
    hstrict.trans_le hgt
  have hnat : (s.card : ℝ) - 1 < (compressionRank (spanSpace T) : ℝ) := by
    nlinarith
  have hle : s.card ≤ compressionRank (spanSpace T) := by
    by_contra! h
    have h' : (compressionRank (spanSpace T) : ℝ) ≤ (s.card : ℝ) - 1 := by
      have h1 : compressionRank (spanSpace T) + 1 ≤ s.card := h
      have h2 : (compressionRank (spanSpace T) : ℝ) + 1 ≤ (s.card : ℝ) := by exact_mod_cast h1
      linarith
    linarith
  exact hle.trans hcr

end GramTraceBound

section PivotAndIntegerLoss

private theorem poly_eq_zero_of_finite_exc (p : Polynomial ℂ) (S : Finset ℂ)
    (h : ∀ t : ℂ, t ∉ S → p.eval t = 0) : p = 0 := by
  by_contra hp
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (S ∪ p.roots.toFinset)
  simp only [Finset.mem_union, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hp] at ht
  exact ht.2 (h t ht.1)

/-- Convert any matrix `A₀` of rank `r` into `fromBlocks 1 0 0 0` via reindexing and units. -/
theorem exists_pivot_transform {I J : Type} [Fintype I] [Fintype J]
    (L : Submodule ℂ (Matrix I J ℂ)) {A₀ : Matrix I J ℂ} (hA₀ : A₀ ∈ L)
    (r : ℕ) (hr : A₀.rank = r) :
    ∃ L' : Submodule ℂ (Matrix (Fin r ⊕ Fin (Fintype.card I - r))
        (Fin r ⊕ Fin (Fintype.card J - r)) ℂ),
      fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0 ∈ L' ∧
      maxRank L' = maxRank L ∧
      compressionRank L' = compressionRank L ∧
      ∃ (eI : Fin r ⊕ Fin (Fintype.card I - r) ≃ I)
        (eJ : Fin r ⊕ Fin (Fintype.card J - r) ≃ J)
        (P : (Matrix (Fin r ⊕ Fin (Fintype.card I - r)) (Fin r ⊕ Fin (Fintype.card I - r)) ℂ)ˣ)
        (Q : (Matrix (Fin r ⊕ Fin (Fintype.card J - r)) (Fin r ⊕ Fin (Fintype.card J - r)) ℂ)ˣ),
        L' = mulSpace P.val (submatrixSpace L eI eJ) Q.val := by
  set m' := Fintype.card I - r
  set n' := Fintype.card J - r
  have hrI : r ≤ Fintype.card I := hr ▸ A₀.rank_le_card_height
  have hrJ : r ≤ Fintype.card J := hr ▸ A₀.rank_le_card_width
  let eI : Fin r ⊕ Fin m' ≃ I :=
    Fintype.equivOfCardEq (by simp [m']; omega)
  let eJ : Fin r ⊕ Fin n' ≃ J :=
    Fintype.equivOfCardEq (by simp [n']; omega)
  let L₁ := submatrixSpace L eI eJ
  let A₁ : Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin n') ℂ := A₀.submatrix eI eJ
  have hA₁_mem : A₁ ∈ L₁ := ⟨A₀, hA₀, rfl⟩
  have hA₁_rank : A₁.rank = r := by
    rw [rank_submatrix, hr]
  obtain ⟨K, c, hc_inj, hc_span, hc_ind⟩ := exists_linearIndependent' ℂ A₁.col
  let _ : Fintype K := Fintype.ofInjective c hc_inj
  have hKcard : Fintype.card K = r := by
    rw [← finrank_span_eq_card hc_ind, hc_span, finrank_span_range_col, hA₁_rank]
  let eK : Fin r ≃ K := Fintype.equivOfCardEq (by simp [hKcard])
  let cols : Fin r → (Fin r ⊕ Fin n') := c ∘ eK
  have hcols_ind : LinearIndependent ℂ (fun k : Fin r => A₁.col (cols k)) :=
    hc_ind.comp eK eK.injective
  have hcols_span : Submodule.span ℂ (Set.range (fun k : Fin r => A₁.col (cols k))) =
      A₁.mulVecLin.range := by
    rw [range_mulVecLin, ← hc_span]
    congr 1
    ext v
    simp only [Set.mem_range, Function.comp_apply, cols]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨eK k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨eK.symm k, by simp⟩
  obtain ⟨W_I, hW_I⟩ := Submodule.exists_isCompl A₁.mulVecLin.range
  have hWI_dim : finrank ℂ W_I = m' := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hW_I
    rw [finrank_range_mulVecLin, hA₁_rank, Module.finrank_pi, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at hsum
    omega
  let eWI : Fin (finrank ℂ W_I) ≃ Fin m' := Fintype.equivOfCardEq (by simp [hWI_dim])
  let bWI := (Module.finBasis ℂ W_I).reindex eWI
  let v : (Fin r ⊕ Fin m') → (Fin r ⊕ Fin m' → ℂ) :=
    Sum.elim (fun k => A₁.col (cols k)) (fun k => (bWI k : Fin r ⊕ Fin m' → ℂ))
  have hv_ind : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have h1 : (∑ k : Fin r, g (Sum.inl k) • A₁.col (cols k)) ∈ A₁.mulVecLin.range := by
      rw [← hcols_span]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have h2 : (∑ k : Fin m', g (Sum.inr k) • (bWI k : Fin r ⊕ Fin m' → ℂ)) ∈ W_I :=
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (bWI k).property
    have h12 : (∑ k : Fin r, g (Sum.inl k) • A₁.col (cols k)) =
        -(∑ k : Fin m', g (Sum.inr k) • (bWI k : Fin r ⊕ Fin m' → ℂ)) := eq_neg_of_add_eq_zero_left hg
    have hmem : (∑ k : Fin r, g (Sum.inl k) • A₁.col (cols k)) ∈ A₁.mulVecLin.range ⊓ W_I :=
      ⟨h1, h12.symm ▸ W_I.neg_mem h2⟩
    rw [hW_I.inf_eq_bot, Submodule.mem_bot] at hmem
    have h2z : (∑ k : Fin m', g (Sum.inr k) • (bWI k : Fin r ⊕ Fin m' → ℂ)) = 0 := by
      change (∑ k : Fin r, g (Sum.inl k) • A₁.col (cols k)) +
        (∑ k : Fin m', g (Sum.inr k) • (bWI k : Fin r ⊕ Fin m' → ℂ)) = 0 at hg
      rwa [hmem, zero_add] at hg
    rintro (k | k)
    · exact Fintype.linearIndependent_iff.mp hcols_ind _ hmem k
    · have h2z' : (∑ j : Fin m', g (Sum.inr j) • bWI j) = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum] using h2z
      exact Fintype.linearIndependent_iff.mp bWI.linearIndependent _ h2z' k
  let P₀ : Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin m') ℂ := Matrix.of fun i k => v k i
  have hP₀_unit : IsUnit P₀ :=
    mulVec_injective_iff_isUnit.mp (mulVec_injective_iff.mpr (by
      have hcol : P₀.col = v := by funext k i; rfl
      rw [hcol]; exact hv_ind))
  have hker_dim : finrank ℂ (LinearMap.ker A₁.mulVecLin) = n' := by
    have hnull := LinearMap.finrank_range_add_finrank_ker A₁.mulVecLin
    rw [finrank_range_mulVecLin, hA₁_rank, Module.finrank_pi, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at hnull
    omega
  let eK2 : Fin (finrank ℂ (LinearMap.ker A₁.mulVecLin)) ≃ Fin n' :=
    Fintype.equivOfCardEq (by simp [hker_dim])
  let bK := (Module.finBasis ℂ (LinearMap.ker A₁.mulVecLin)).reindex eK2
  let w : (Fin r ⊕ Fin n') → (Fin r ⊕ Fin n' → ℂ) :=
    Sum.elim (fun k => Pi.single (cols k) (1 : ℂ)) (fun k => (bK k : Fin r ⊕ Fin n' → ℂ))
  have hw_ind : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hA_hg : A₁ *ᵥ (∑ x, g x • w x) = 0 := by rw [hg, mulVec_zero]
    rw [Fintype.sum_sum_type, mulVec_add, mulVec_sum, mulVec_sum] at hA_hg
    have hker0 : ∑ k : Fin n', A₁ *ᵥ (g (Sum.inr k) • w (Sum.inr k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      change A₁ *ᵥ (g (Sum.inr k) • (bK k : Fin r ⊕ Fin n' → ℂ)) = 0
      rw [mulVec_smul, show A₁ *ᵥ (bK k : Fin r ⊕ Fin n' → ℂ) = 0 from (bK k).property, smul_zero]
    rw [hker0, add_zero] at hA_hg
    have hcol0 : ∑ k : Fin r, g (Sum.inl k) • A₁.col (cols k) = 0 := by
      convert hA_hg using 2 with k
      change g (Sum.inl k) • A₁.col (cols k) = A₁ *ᵥ (g (Sum.inl k) • Pi.single (cols k) 1)
      rw [mulVec_smul, mulVec_single]
      simp [Matrix.col]
    have hgl : ∀ k : Fin r, g (Sum.inl k) = 0 :=
      Fintype.linearIndependent_iff.mp hcols_ind _ hcol0
    rw [Fintype.sum_sum_type] at hg
    have h1z : ∑ k : Fin r, g (Sum.inl k) • w (Sum.inl k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hgl k, zero_smul]
    rw [h1z, zero_add] at hg
    have h2z : ∑ k : Fin n', g (Sum.inr k) • bK k = 0 := by
      apply Subtype.ext
      simpa [w, Submodule.coe_sum] using hg
    rintro (k | k)
    · exact hgl k
    · exact Fintype.linearIndependent_iff.mp bK.linearIndependent _ h2z k
  let Q₀ : Matrix (Fin r ⊕ Fin n') (Fin r ⊕ Fin n') ℂ := Matrix.of fun j k => w k j
  have hQ₀_unit : IsUnit Q₀ :=
    mulVec_injective_iff_isUnit.mp (mulVec_injective_iff.mpr (by
      have hcol : Q₀.col = w := by funext k j; rfl
      rw [hcol]; exact hw_ind))
  let Pu := hP₀_unit.unit⁻¹
  let Qu := hQ₀_unit.unit
  let blkMat : Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin n') ℂ :=
    fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0
  have hblock : Pu.val * A₁ * Qu.val = blkMat := by
    have hmul : A₁ * Q₀ = P₀ * blkMat := by
      apply Matrix.ext_of_mulVec_single
      intro k
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      cases k with
      | inl a =>
        have hL : Q₀ *ᵥ Pi.single (Sum.inl a) (1 : ℂ) = Pi.single (cols a) 1 := by
          ext j; simp [Q₀, w, mulVec_single, Function.swap]
        have hR : blkMat *ᵥ Pi.single (Sum.inl a) 1 = Pi.single (Sum.inl a) 1 := by
          ext i; cases i <;> simp [blkMat, mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm]
        rw [hL, hR]
        ext i
        simp [P₀, v, mulVec_single, Matrix.col, Function.swap]
      | inr b =>
        have hL : Q₀ *ᵥ Pi.single (Sum.inr b) (1 : ℂ) = (bK b : Fin r ⊕ Fin n' → ℂ) := by
          ext j; simp [Q₀, w, mulVec_single, Function.swap]
        have hR : blkMat *ᵥ Pi.single (Sum.inr b) 1 = 0 := by
          ext i; cases i <;> simp [blkMat, mulVec_single]
        rw [hL, hR, mulVec_zero]
        exact (bK b).property
    have hPinv : Pu.val * P₀ = 1 := Units.inv_mul hP₀_unit.unit
    calc Pu.val * A₁ * Qu.val
        = Pu.val * (A₁ * Q₀) := by rw [Matrix.mul_assoc]; rfl
      _ = Pu.val * (P₀ * blkMat) := by rw [hmul]
      _ = (Pu.val * P₀) * blkMat := by rw [Matrix.mul_assoc]
      _ = blkMat := by rw [hPinv, Matrix.one_mul]
  let L' := mulSpace Pu.val L₁ Qu.val
  refine ⟨L', ⟨A₁, hA₁_mem, hblock⟩, ?_, ?_, ⟨eI, eJ, Pu, Qu, rfl⟩⟩
  · rw [maxRank_mulSpace_units, maxRank_submatrixSpace_equiv]
  · rw [compressionRank_mulSpace_units, compressionRank_submatrixSpace_equiv]

section BlockForm
variable {r m' n' : ℕ}
variable {L : Submodule ℂ (Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin n') ℂ)}

private abbrev pivotMat (r m' n' : ℕ) : Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin n') ℂ :=
  fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0

private theorem pivotMat_rank : (pivotMat r m' n').rank = r := by
  let efun : Fin r → (Fin r ⊕ Fin m' → ℂ) := fun k => Pi.single (Sum.inl k) (1 : ℂ)
  have hrg : (pivotMat r m' n').mulVecLin.range = Submodule.span ℂ (Set.range efun) := by
    rw [range_mulVecLin]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      cases j with
      | inl k =>
        have hcol : (pivotMat r m' n').col (Sum.inl k) = efun k := by
          ext i; cases i <;> simp [pivotMat, efun, Matrix.col, Matrix.one_apply, Pi.single_apply, eq_comm]
        rw [hcol]
        exact Submodule.subset_span ⟨k, rfl⟩
      | inr k =>
        have hcol : (pivotMat r m' n').col (Sum.inr k) = 0 := by
          ext i; cases i <;> simp [pivotMat, Matrix.col]
        rw [hcol]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hcol : (pivotMat r m' n').col (Sum.inl k) = efun k := by
        ext i; cases i <;> simp [pivotMat, efun, Matrix.col, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [← hcol]
      exact Submodule.subset_span ⟨Sum.inl k, rfl⟩
  rw [← finrank_range_mulVecLin, hrg]
  have hind : LinearIndependent ℂ efun := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hk := congrFun hg (Sum.inl k)
    simpa [efun, Pi.single_apply] using hk
  rw [finrank_span_eq_card hind, Fintype.card_fin]

/-- Lower-right block vanishes for every matrix in a pivot-normalized space. -/
theorem block_lower_right_zero (hpiv : pivotMat r m' n' ∈ L) (hmax : maxRank L ≤ r)
    {B : Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin n') ℂ} (hB : B ∈ L) :
    B.toBlocks₂₂ = 0 := by
  ext i j
  let x : Fin r ⊕ Fin n' → ℂ := Pi.single (Sum.inr j) (1 : ℂ)
  have hx : pivotMat r m' n' *ᵥ x = 0 := by
    ext k; cases k <;> simp [pivotMat, x, mulVec_single]
  have hcomp : ∀ t : ℂ, (pivotMat r m' n' + t • B).rank ≤ (pivotMat r m' n').rank := by
    intro t
    rw [pivotMat_rank]
    exact maxRank_le_iff.mp hmax _ (L.add_mem hpiv (L.smul_mem t hB))
  obtain ⟨y, hy⟩ := maximal_compression (pivotMat r m' n') B hcomp x hx
  have hrow := congrFun hy (Sum.inr i)
  have hL : (pivotMat r m' n' *ᵥ y) (Sum.inr i) = 0 := by
    simp [pivotMat, mulVec, dotProduct, Fintype.sum_sum_type]
  have hR : (B *ᵥ x) (Sum.inr i) = B.toBlocks₂₂ i j := by
    simp [x, mulVec_single, Matrix.toBlocks₂₂]
  rw [mulVecLin_apply] at hrow
  exact hR.symm.trans (hrow.symm.trans hL)

private theorem rank_gt_of_block_diag_nonzero {A : Matrix (Fin r) (Fin r) ℂ} (hA : IsUnit A)
    {D : Matrix (Fin m') (Fin n') ℂ} (hD : D ≠ 0) :
    r < (fromBlocks A 0 0 D).rank := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, D *ᵥ Pi.single j₀ (1 : ℂ) ≠ 0 := by
    by_contra! h
    apply hD
    ext i j
    simpa [mulVec_single] using congrFun (h j) i
  let f : Option (Fin r) → (Fin r ⊕ Fin m' → ℂ) := fun o =>
    match o with
    | some k => (fromBlocks A 0 0 D) *ᵥ Pi.single (Sum.inl k) 1
    | none => (fromBlocks A 0 0 D) *ᵥ Pi.single (Sum.inr j₀) 1
  have hind : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hnone : g none = 0 := by
      have hinr : ∀ i : Fin m', (∑ o : Option (Fin r), g o • f o) (Sum.inr i) = 0 :=
        fun i => congrFun hg (Sum.inr i)
      have hvec : g none • (D *ᵥ Pi.single j₀ (1 : ℂ)) = 0 := by
        ext i
        have hi := hinr i
        rw [Fintype.sum_option] at hi
        have hzero : ∑ k : Fin r, (g (some k) • f (some k)) (Sum.inr i) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [f, mulVec_single]
        rw [Pi.add_apply, Finset.sum_apply] at hi
        rw [hzero, add_zero] at hi
        simpa [f, mulVec_single] using hi
      exact (smul_eq_zero.mp hvec).resolve_right hj₀
    have hsome : ∀ k : Fin r, g (some k) = 0 := by
      have hvec : A *ᵥ (fun k => g (some k)) = 0 := by
        ext i
        have hi := congrFun hg (Sum.inl i)
        rw [Fintype.sum_option, hnone, zero_smul, zero_add] at hi
        simpa [f, mulVec_single, mulVec, dotProduct, mul_comm] using hi
      have hzero : (fun k => g (some k)) = 0 :=
        mulVec_injective_iff_isUnit.mpr hA (by rw [hvec, mulVec_zero])
      exact fun k => congrFun hzero k
    rintro (_ | k)
    · exact hnone
    · exact hsome k
  have hmem : ∀ o, f o ∈ (fromBlocks A 0 0 D).mulVecLin.range := by
    rintro (_ | k)
    · exact ⟨Pi.single (Sum.inr j₀) 1, rfl⟩
    · exact ⟨Pi.single (Sum.inl k) 1, rfl⟩
  have hle : Submodule.span ℂ (Set.range f) ≤ (fromBlocks A 0 0 D).mulVecLin.range := by
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    exact hmem o
  have hfin := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hind, Fintype.card_option, Fintype.card_fin,
    finrank_range_mulVecLin] at hfin
  omega

/-- Schur complement quadratic and cubic identities `R Q = 0` and `R P Q = 0`. -/
theorem block_schur_identities (hpiv : pivotMat r m' n' ∈ L) (hmax : maxRank L ≤ r)
    {B : Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin n') ℂ} (hB : B ∈ L) :
    B.toBlocks₂₁ * B.toBlocks₁₂ = 0 ∧ B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := by
  set P := B.toBlocks₁₁
  set Q := B.toBlocks₁₂
  set R := B.toBlocks₂₁
  have hS : B.toBlocks₂₂ = 0 := block_lower_right_zero hpiv hmax hB
  have hB_eq : B = fromBlocks P Q R 0 := by
    rw [← hS]; exact (fromBlocks_toBlocks B).symm
  let Mpoly : Matrix (Fin r) (Fin r) (Polynomial ℂ) :=
    (1 : Matrix (Fin r) (Fin r) (Polynomial ℂ)) + (Polynomial.X : Polynomial ℂ) • P.map Polynomial.C
  let dpoly : Polynomial ℂ := Mpoly.det
  let apoly : Matrix (Fin r) (Fin r) (Polynomial ℂ) := Mpoly.adjugate
  have hM_eval (t : ℂ) : Mpoly.map (Polynomial.evalRingHom t) = 1 + t • P := by
    ext i j
    by_cases h : i = j <;> simp [Mpoly, h] <;> ring
  have hd_eval (t : ℂ) : dpoly.eval t = (1 + t • P).det := by
    change (Polynomial.evalRingHom t) Mpoly.det = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det (hM_eval t)
  have hd_ne : dpoly ≠ 0 := by
    intro hz
    have h0 := hd_eval 0
    rw [hz, Polynomial.eval_zero, zero_smul, add_zero, det_one] at h0
    exact zero_ne_one h0
  have ha_eval (t : ℂ) : apoly.map (Polynomial.evalRingHom t) = (1 + t • P).adjugate := by
    change (Polynomial.evalRingHom t).mapMatrix Mpoly.adjugate = _
    rw [RingHom.map_adjugate]
    exact congrArg Matrix.adjugate (hM_eval t)
  have hzero_on (t : ℂ) (ht : t ≠ 0) (hd : dpoly.eval t ≠ 0) :
      R * (1 + t • P).adjugate * Q = 0 := by
    let Mt := (1 : Matrix (Fin r) (Fin r) ℂ) + t • P
    have hdet : IsUnit Mt.det := isUnit_iff_ne_zero.mpr (by rwa [← hd_eval])
    have hMt : IsUnit Mt := (Mt.isUnit_iff_isUnit_det).mpr hdet
    let L_el : Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin m') ℂ :=
      fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 (-(t • R) * Mt⁻¹)
        (1 : Matrix (Fin m') (Fin m') ℂ)
    let R_el : Matrix (Fin r ⊕ Fin n') (Fin r ⊕ Fin n') ℂ :=
      fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) (-Mt⁻¹ * (t • Q)) 0
        (1 : Matrix (Fin n') (Fin n') ℂ)
    have hcomb : pivotMat r m' n' + t • B = fromBlocks Mt (t • Q) (t • R) 0 := by
      rw [hB_eq, pivotMat, fromBlocks_smul, fromBlocks_add]
      simp [Mt]
    have helim : L_el * (pivotMat r m' n' + t • B) * R_el =
        fromBlocks Mt (0 : Matrix (Fin r) (Fin n') ℂ) (0 : Matrix (Fin m') (Fin r) ℂ)
          (-(t • R) * Mt⁻¹ * (t • Q)) := by
      rw [hcomb]
      simp only [L_el, R_el, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg]
      congr 1
      · rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul, neg_add_cancel]
      · rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one, neg_add_cancel]
      · rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one, neg_add_cancel,
          Matrix.zero_mul, neg_zero, zero_add]
    have hrk : (fromBlocks Mt 0 0 (-(t • R) * Mt⁻¹ * (t • Q))).rank ≤ r := by
      rw [← helim]
      exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
        (maxRank_le_iff.mp hmax _ (L.add_mem hpiv (L.smul_mem t hB))))
    have hschur : -(t • R) * Mt⁻¹ * (t • Q) = 0 := by
      by_contra hne
      exact (rank_gt_of_block_diag_nonzero hMt hne).not_ge hrk
    have hschur' : R * Mt⁻¹ * Q = 0 := by
      have h1 : (-(t * t)) • (R * Mt⁻¹ * Q) = 0 := by
        simpa [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] using hschur
      exact (smul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (mul_ne_zero ht ht))
    have hadj : Mt.adjugate = Mt.det • Mt⁻¹ := by
      calc Mt.adjugate = (Mt⁻¹ * Mt) * Mt.adjugate := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
        _ = Mt⁻¹ * (Mt * Mt.adjugate) := by rw [Matrix.mul_assoc]
        _ = Mt⁻¹ * (Mt.det • (1 : Matrix (Fin r) (Fin r) ℂ)) := by rw [Matrix.mul_adjugate]
        _ = Mt.det • Mt⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [show 1 + t • P = Mt from rfl, hadj, Matrix.mul_smul, Matrix.smul_mul, hschur', smul_zero]
  let polyMat : Matrix (Fin m') (Fin n') (Polynomial ℂ) :=
    R.map Polynomial.C * apoly * Q.map Polynomial.C
  have hpolyMat_zero : polyMat = 0 := by
    apply Matrix.ext
    intro i j
    apply poly_eq_zero_of_finite_exc _ ({0} ∪ dpoly.roots.toFinset)
    intro t ht
    simp only [Finset.mem_union, Finset.mem_singleton, Multiset.mem_toFinset,
      Polynomial.mem_roots hd_ne, not_or] at ht
    have hev : (polyMat i j).eval t = (R * (1 + t • P).adjugate * Q) i j := by
      change (Polynomial.evalRingHom t) ((R.map Polynomial.C * apoly * Q.map Polynomial.C) i j) = _
      have hmap : (R.map Polynomial.C * apoly * Q.map Polynomial.C).map (Polynomial.evalRingHom t) =
          R * (1 + t • P).adjugate * Q := by
        rw [Matrix.map_mul, Matrix.map_mul, ha_eval]
        congr 1
        · congr 1; ext a b; simp
        · ext a b; simp
      rw [← hmap]
      rfl
    rw [hev, hzero_on t ht.1 ht.2, Matrix.zero_apply]
  have hRQ : R * Q = 0 := by
    have h0 := congrArg (fun M => M.map (Polynomial.evalRingHom (0 : ℂ))) hpolyMat_zero
    rw [Matrix.map_zero _ (map_zero _)] at h0
    have hlhs : polyMat.map (Polynomial.evalRingHom (0 : ℂ)) = R * Q := by
      have hR : (R.map Polynomial.C).map (Polynomial.evalRingHom (0 : ℂ)) = R := by ext a b; simp
      have hQ : (Q.map Polynomial.C).map (Polynomial.evalRingHom (0 : ℂ)) = Q := by ext a b; simp
      calc polyMat.map (Polynomial.evalRingHom (0 : ℂ))
          = (R.map Polynomial.C).map (Polynomial.evalRingHom (0 : ℂ)) *
              apoly.map (Polynomial.evalRingHom (0 : ℂ)) *
              (Q.map Polynomial.C).map (Polynomial.evalRingHom (0 : ℂ)) := by
            dsimp only [polyMat]; rw [Matrix.map_mul, Matrix.map_mul]
        _ = R * (1 + (0 : ℂ) • P).adjugate * Q := by rw [hR, ha_eval, hQ]
        _ = R * Q := by simp
    rwa [hlhs] at h0
  have hmadj : Mpoly * apoly = dpoly • (1 : Matrix (Fin r) (Fin r) (Polynomial ℂ)) :=
    Matrix.mul_adjugate Mpoly
  have hstep : apoly + (Polynomial.X : Polynomial ℂ) • (P.map Polynomial.C * apoly) =
      dpoly • (1 : Matrix (Fin r) (Fin r) (Polynomial ℂ)) := by
    simpa [Mpoly, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] using hmadj
  have hstep2 : polyMat + (Polynomial.X : Polynomial ℂ) • (R.map Polynomial.C * P.map Polynomial.C * apoly * Q.map Polynomial.C) =
      dpoly • (R.map Polynomial.C * Q.map Polynomial.C) := by
    have h := congrArg (fun X => R.map Polynomial.C * X * Q.map Polynomial.C) hstep
    simpa [polyMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc] using h
  have hRQ_poly : R.map Polynomial.C * Q.map Polynomial.C = 0 := by
    rw [← Matrix.map_mul, hRQ, Matrix.map_zero _ (map_zero _)]
  rw [hpolyMat_zero, zero_add, hRQ_poly, smul_zero] at hstep2
  have hcub_poly : R.map Polynomial.C * P.map Polynomial.C * apoly * Q.map Polynomial.C = 0 := by
    apply Matrix.ext
    intro i j
    have hij := congrArg (fun M => M i j) hstep2
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
    exact (mul_eq_zero.mp hij).resolve_left Polynomial.X_ne_zero
  have hRPQ : R * P * Q = 0 := by
    have h0 := congrArg (fun M => M.map (Polynomial.evalRingHom (0 : ℂ))) hcub_poly
    rw [Matrix.map_zero _ (map_zero _)] at h0
    have hlhs : (R.map Polynomial.C * P.map Polynomial.C * apoly * Q.map Polynomial.C).map
        (Polynomial.evalRingHom (0 : ℂ)) = R * P * Q := by
      have hR : (R.map Polynomial.C).map (Polynomial.evalRingHom (0 : ℂ)) = R := by ext a b; simp
      have hP : (P.map Polynomial.C).map (Polynomial.evalRingHom (0 : ℂ)) = P := by ext a b; simp
      have hQ : (Q.map Polynomial.C).map (Polynomial.evalRingHom (0 : ℂ)) = Q := by ext a b; simp
      calc (R.map Polynomial.C * P.map Polynomial.C * apoly * Q.map Polynomial.C).map
              (Polynomial.evalRingHom (0 : ℂ))
          = (R.map Polynomial.C).map (Polynomial.evalRingHom (0 : ℂ)) *
              (P.map Polynomial.C).map (Polynomial.evalRingHom (0 : ℂ)) *
              apoly.map (Polynomial.evalRingHom (0 : ℂ)) *
              (Q.map Polynomial.C).map (Polynomial.evalRingHom (0 : ℂ)) := by
            rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]
        _ = R * P * (1 + (0 : ℂ) • P).adjugate * Q := by rw [hR, hP, ha_eval, hQ]
        _ = R * P * Q := by simp
    rwa [hlhs] at h0
  exact ⟨hRQ, hRPQ⟩

private def toBlocks12LM (r m' n' : ℕ) :
    Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin n') ℂ →ₗ[ℂ] Matrix (Fin r) (Fin n') ℂ where
  toFun B := B.toBlocks₁₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def toBlocks21LM (r m' n' : ℕ) :
    Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin n') ℂ →ₗ[ℂ] Matrix (Fin m') (Fin r) ℂ where
  toFun B := B.toBlocks₂₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projected upper-right block space `Q(L)`. -/
def QSpace (L : Submodule ℂ (Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin n') ℂ)) :
    Submodule ℂ (Matrix (Fin r) (Fin n') ℂ) :=
  L.map (toBlocks12LM r m' n')

/-- Projected lower-left block space `R(L)`. -/
def RSpace (L : Submodule ℂ (Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin n') ℂ)) :
    Submodule ℂ (Matrix (Fin m') (Fin r) ℂ) :=
  L.map (toBlocks21LM r m' n')

private lemma eval_det_linear_combo {k : ℕ} (M₁ M₂ : Matrix (Fin k) (Fin k) ℂ) (t : ℂ) :
    (Matrix.of fun i j =>
      ((1 : Polynomial ℂ) - Polynomial.X) * Polynomial.C (M₁ i j) +
        Polynomial.X * Polynomial.C (M₂ i j)).det.eval t =
    ((1 - t) • M₁ + t • M₂).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C]

private lemma eval_det_add_X_smul {k : ℕ} (M₁ M₂ : Matrix (Fin k) (Fin k) ℂ) (t : ℂ) :
    (Matrix.of fun i j =>
      Polynomial.C (M₁ i j) + Polynomial.X * Polynomial.C (M₂ i j)).det.eval t =
    (M₁ + t • M₂).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]

theorem maxRank_Q_add_R_le (hpiv : pivotMat r m' n' ∈ L) (hmax : maxRank L ≤ r) :
    maxRank (QSpace L) + maxRank (RSpace L) ≤ r := by
  obtain ⟨Q₁, hQ₁_mem, hq⟩ := exists_rank_eq_maxRank (QSpace L)
  obtain ⟨B₁, hB₁, rfl⟩ := Submodule.mem_map.mp hQ₁_mem
  obtain ⟨R₂, hR₂_mem, hs⟩ := exists_rank_eq_maxRank (RSpace L)
  obtain ⟨B₂, hB₂, rfl⟩ := Submodule.mem_map.mp hR₂_mem
  change B₁.toBlocks₁₂.rank = maxRank (QSpace L) at hq
  change B₂.toBlocks₂₁.rank = maxRank (RSpace L) at hs
  obtain ⟨r₁, c₁, hdet₁⟩ := rank_minor B₁.toBlocks₁₂
  obtain ⟨r₂, c₂, hdet₂⟩ := rank_minor B₂.toBlocks₂₁
  let Q₁s : Matrix (Fin B₁.toBlocks₁₂.rank) (Fin B₁.toBlocks₁₂.rank) ℂ := B₁.toBlocks₁₂.submatrix r₁ c₁
  let Q₂s : Matrix (Fin B₁.toBlocks₁₂.rank) (Fin B₁.toBlocks₁₂.rank) ℂ := B₂.toBlocks₁₂.submatrix r₁ c₁
  let R₁s : Matrix (Fin B₂.toBlocks₂₁.rank) (Fin B₂.toBlocks₂₁.rank) ℂ := B₁.toBlocks₂₁.submatrix r₂ c₂
  let R₂s : Matrix (Fin B₂.toBlocks₂₁.rank) (Fin B₂.toBlocks₂₁.rank) ℂ := B₂.toBlocks₂₁.submatrix r₂ c₂
  let Qpoly : Matrix (Fin B₁.toBlocks₁₂.rank) (Fin B₁.toBlocks₁₂.rank) (Polynomial ℂ) :=
    Matrix.of fun i j =>
      ((1 : Polynomial ℂ) - Polynomial.X) * Polynomial.C (Q₁s i j) +
        Polynomial.X * Polynomial.C (Q₂s i j)
  let Rpoly : Matrix (Fin B₂.toBlocks₂₁.rank) (Fin B₂.toBlocks₂₁.rank) (Polynomial ℂ) :=
    Matrix.of fun i j =>
      ((1 : Polynomial ℂ) - Polynomial.X) * Polynomial.C (R₁s i j) +
        Polynomial.X * Polynomial.C (R₂s i j)
  have hQ_eval (t : ℂ) : Qpoly.det.eval t =
      (((1 - t) • B₁ + t • B₂).toBlocks₁₂.submatrix r₁ c₁).det :=
    eval_det_linear_combo Q₁s Q₂s t
  have hR_eval (t : ℂ) : Rpoly.det.eval t =
      (((1 - t) • B₁ + t • B₂).toBlocks₂₁.submatrix r₂ c₂).det :=
    eval_det_linear_combo R₁s R₂s t
  have hQ_ne : Qpoly.det ≠ 0 := by
    intro hz
    have h0 := hQ_eval 0
    rw [hz, Polynomial.eval_zero, sub_zero, one_smul, zero_smul, add_zero] at h0
    exact hdet₁ h0.symm
  have hR_ne : Rpoly.det ≠ 0 := by
    intro hz
    have h1 := hR_eval 1
    rw [hz, Polynomial.eval_zero, sub_self, zero_smul, one_smul, zero_add] at h1
    exact hdet₂ h1.symm
  have hprod_ne : Qpoly.det * Rpoly.det ≠ 0 := mul_ne_zero hQ_ne hR_ne
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℂ, (Qpoly.det * Rpoly.det).eval t₀ ≠ 0 := by
    by_contra! h
    exact hprod_ne (poly_eq_zero_of_finite_exc _ ∅ fun t _ => h t)
  rw [Polynomial.eval_mul] at ht₀
  have htQ : (((1 - t₀) • B₁ + t₀ • B₂).toBlocks₁₂.submatrix r₁ c₁).det ≠ 0 := by
    rw [← hQ_eval]; exact left_ne_zero_of_mul ht₀
  have htR : (((1 - t₀) • B₁ + t₀ • B₂).toBlocks₂₁.submatrix r₂ c₂).det ≠ 0 := by
    rw [← hR_eval]; exact right_ne_zero_of_mul ht₀
  let B := (1 - t₀) • B₁ + t₀ • B₂
  have hB : B ∈ L := L.add_mem (L.smul_mem _ hB₁) (L.smul_mem _ hB₂)
  have hRQ : B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := (block_schur_identities hpiv hmax hB).1
  have hrQ : B₁.toBlocks₁₂.rank ≤ B.toBlocks₁₂.rank := by
    have e := rank_of_det_ne_zero htQ
    rw [Fintype.card_fin] at e
    exact e.symm.le.trans (rank_submatrix_le_of_finite_width _ _ _)
  have hrR : B₂.toBlocks₂₁.rank ≤ B.toBlocks₂₁.rank := by
    have e := rank_of_det_ne_zero htR
    rw [Fintype.card_fin] at e
    exact e.symm.le.trans (rank_submatrix_le_of_finite_width _ _ _)
  have hle_ker : B.toBlocks₁₂.mulVecLin.range ≤ LinearMap.ker B.toBlocks₂₁.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hRQ, zero_mulVec]
  have hnull := LinearMap.finrank_range_add_finrank_ker B.toBlocks₂₁.mulVecLin
  rw [finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at hnull
  have hfin := Submodule.finrank_mono hle_ker
  rw [finrank_range_mulVecLin] at hfin
  omega

theorem compressionRank_le_add_Q (hpiv : pivotMat r m' n' ∈ L) (hmax : maxRank L ≤ r) :
    compressionRank L ≤ r + compressionRank (QSpace L) := by
  obtain ⟨Uq, hUq⟩ := exists_compressionRank_eq (QSpace L)
  let emb : (Fin n' → ℂ) →ₗ[ℂ] (Fin r ⊕ Fin n' → ℂ) := {
    toFun := fun u => Sum.elim 0 u
    map_add' := fun u v => by ext (i | j) <;> simp
    map_smul' := fun c u => by ext (i | j) <;> simp
  }
  have hemb_inj : Function.Injective emb := by
    intro u v h
    ext j
    simpa [emb] using congrFun h (Sum.inr j)
  let U : Submodule ℂ (Fin r ⊕ Fin n' → ℂ) := Uq.map emb
  have hU_dim : finrank ℂ U = finrank ℂ Uq := finrank_map_inj hemb_inj Uq
  let embI : (Fin r → ℂ) →ₗ[ℂ] (Fin r ⊕ Fin m' → ℂ) := {
    toFun := fun v => Sum.elim v 0
    map_add' := fun u v => by ext (i | j) <;> simp
    map_smul' := fun c u => by ext (i | j) <;> simp
  }
  have him : imageSubspace L U ≤ (imageSubspace (QSpace L) Uq).map embI := by
    rw [imageSubspace_le_iff]
    rintro B hB _ ⟨u, hu, rfl⟩
    have hS : B.toBlocks₂₂ = 0 := block_lower_right_zero hpiv hmax hB
    have hBmem : B.toBlocks₁₂ ∈ QSpace L := ⟨B, hB, rfl⟩
    refine ⟨B.toBlocks₁₂ *ᵥ u, mulVec_mem_imageSubspace hBmem hu, ?_⟩
    ext (i | i)
    · simp [emb, embI, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₂]
    · have h0 : (B.toBlocks₂₂ *ᵥ u) i = 0 := by rw [hS, zero_mulVec]; rfl
      simpa [emb, embI, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₂₂] using h0.symm
  have him_dim : finrank ℂ (imageSubspace L U) ≤ finrank ℂ (imageSubspace (QSpace L) Uq) :=
    (Submodule.finrank_mono him).trans (Submodule.finrank_map_le _ _)
  have hU_le : finrank ℂ Uq ≤ n' := by
    simpa [Module.finrank_pi] using Submodule.finrank_le Uq
  have hcost : compressionCost L U ≤ r + compressionCost (QSpace L) Uq := by
    unfold compressionCost
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hU_dim]
    omega
  exact (compressionRank_le L U).trans (hcost.trans (by rw [hUq]))

theorem compressionRank_le_add_R (hpiv : pivotMat r m' n' ∈ L) (hmax : maxRank L ≤ r) :
    compressionRank L ≤ r + compressionRank (RSpace L) := by
  have hpivT : pivotMat r n' m' ∈ transposeSpace L := by
    rw [mem_transposeSpace]
    convert hpiv using 1
    ext (i | i) (j | j) <;> simp [pivotMat, Matrix.one_apply, eq_comm]
  have hmaxT : maxRank (transposeSpace L) ≤ r := by
    rwa [maxRank_transpose]
  have hQ_eq : QSpace (transposeSpace L) = transposeSpace (RSpace L) := by
    ext A
    simp only [QSpace, RSpace, transposeSpace, Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨B.toBlocks₂₁, ⟨B, hB, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨Bᵀ, ⟨B, hB, rfl⟩, rfl⟩
  have h := compressionRank_le_add_Q hpivT hmaxT
  rwa [compressionRank_transpose, hQ_eq, compressionRank_transpose] at h

end BlockForm

/-- Equation (4b): Derksen-Makam integer loss `n(L) <= 2 c(L) - 1` for `c(L) > 0`. -/
theorem compressionRank_le_two_mul_maxRank_sub_one :
    ∀ (r : ℕ), 0 < r → ∀ {I J : Type} [Fintype I] [Fintype J]
      (L : Submodule ℂ (Matrix I J ℂ)), maxRank L = r → compressionRank L ≤ 2 * r - 1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr I J _ _ L hL
    obtain ⟨A₀, hA₀, hA₀r⟩ := exists_rank_eq_maxRank L
    obtain ⟨L', hpiv, hmax', hcr', _⟩ := exists_pivot_transform L hA₀ r (hA₀r.trans hL)
    have hmax_le : maxRank L' ≤ r := by rw [hmax', hL]
    have hsum := maxRank_Q_add_R_le hpiv hmax_le
    have hQ := compressionRank_le_add_Q hpiv hmax_le
    have hR := compressionRank_le_add_R hpiv hmax_le
    rw [hcr'] at hQ hR
    by_cases hle : maxRank (QSpace L') ≤ maxRank (RSpace L')
    · set u := maxRank (QSpace L')
      have hu : 2 * u ≤ r := by omega
      rcases Nat.eq_zero_or_pos u with hu0 | hupos
      · have hcr0 : compressionRank (QSpace L') = 0 := by
          rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact hu0
        omega
      · have hcrQ := ih u (by omega) hupos (QSpace L') rfl
        omega
    · set u := maxRank (RSpace L')
      have hu : 2 * u ≤ r := by omega
      rcases Nat.eq_zero_or_pos u with hu0 | hupos
      · have hcr0 : compressionRank (RSpace L') = 0 := by
          rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact hu0
        omega
      · have hcrR := ih u (by omega) hupos (RSpace L') rfl
        omega

theorem compressionRank_le_two_mul_maxRank {I J : Type} [Fintype I] [Fintype J]
    (L : Submodule ℂ (Matrix I J ℂ)) :
    compressionRank L ≤ 2 * maxRank L := by
  rcases Nat.eq_zero_or_pos (maxRank L) with h0 | hpos
  · have hc0 : compressionRank L = 0 := by
      rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact h0
    omega
  · exact (compressionRank_le_two_mul_maxRank_sub_one (maxRank L) hpos L rfl).trans (by omega)

theorem compressionRank_eq_one_of_maxRank_eq_one {I J : Type} [Fintype I] [Fintype J]
    (L : Submodule ℂ (Matrix I J ℂ)) (h1 : maxRank L = 1) :
    compressionRank L = 1 := by
  have hlo := maxRank_le_compressionRank L
  have hhi := compressionRank_le_two_mul_maxRank_sub_one 1 (by omega) L h1
  omega

end PivotAndIntegerLoss

section SecondUnitOfLoss

/-- Joint row span of a matrix space `L <= Matrix I J C`, as a subspace of `J -> C`. -/
def jointRowSpan {I J : Type} [Fintype I] [Fintype J] (L : Submodule ℂ (Matrix I J ℂ)) :
    Submodule ℂ (J → ℂ) :=
  imageSubspace (transposeSpace L) ⊤

theorem row_mem_jointRowSpan {I J : Type} [Fintype I] [Fintype J]
    {L : Submodule ℂ (Matrix I J ℂ)} {A : Matrix I J ℂ} (hA : A ∈ L) (i : I) :
    A.row i ∈ jointRowSpan L := by
  have hmem : Aᵀ *ᵥ Pi.single i (1 : ℂ) ∈ imageSubspace (transposeSpace L) ⊤ :=
    mulVec_mem_imageSubspace (mem_transposeSpace.mpr (by simpa using hA)) Submodule.mem_top
  have heq : A.row i = Aᵀ *ᵥ Pi.single i (1 : ℂ) := by
    ext j
    simp [Matrix.row, mulVec, dotProduct, Pi.single_apply, transpose_apply]
  rw [heq]
  exact hmem

theorem jointRowSpan_le_iff {I J : Type} [Fintype I] [Fintype J]
    {L : Submodule ℂ (Matrix I J ℂ)} {W : Submodule ℂ (J → ℂ)} :
    jointRowSpan L ≤ W ↔ ∀ A ∈ L, ∀ i : I, A.row i ∈ W := by
  constructor
  · intro h A hA i
    exact h (row_mem_jointRowSpan hA i)
  · intro h
    rw [jointRowSpan, imageSubspace_le_iff]
    intro B hB u _
    rw [mem_transposeSpace] at hB
    have hu : B *ᵥ u = ∑ i : I, u i • (Bᵀ).row i := by
      ext j
      simp [mulVec, dotProduct, Matrix.row, mul_comm]
    rw [hu]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h Bᵀ hB i)

theorem finrank_jointRowSpan_mulSpace_units {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (P : (Matrix I I ℂ)ˣ) (L : Submodule ℂ (Matrix I J ℂ)) (Q : (Matrix J J ℂ)ˣ) :
    finrank ℂ (jointRowSpan (mulSpace P.val L Q.val)) = finrank ℂ (jointRowSpan L) := by
  have hmap : jointRowSpan (mulSpace P.val L Q.val) =
      (jointRowSpan L).map Q.valᵀ.mulVecLin := by
    apply le_antisymm
    · rw [jointRowSpan_le_iff]
      rintro _ ⟨A, hA, rfl⟩ i
      change (P.val * A * Q.val).row i ∈ (jointRowSpan L).map Q.valᵀ.mulVecLin
      refine ⟨(P.val * A).row i, ?_, ?_⟩
      · have hrow : (P.val * A).row i = ∑ k : I, P.val i k • A.row k := by
          ext j; simp [Matrix.row, Matrix.mul_apply]
        rw [hrow]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (row_mem_jointRowSpan hA k)
      · ext j
        simp only [mulVecLin_apply, mulVec, dotProduct, Matrix.row, Matrix.mul_apply,
          transpose_apply, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
    · rw [Submodule.map_le_iff_le_comap, jointRowSpan_le_iff]
      intro A hA i
      change Q.valᵀ *ᵥ A.row i ∈ jointRowSpan (mulSpace P.val L Q.val)
      have hPinv : (↑P⁻¹ : Matrix I I ℂ) * P.val = 1 := Units.inv_mul P
      have hmemM : P.val * A * Q.val ∈ mulSpace P.val L Q.val := ⟨A, hA, rfl⟩
      have hrow : Q.valᵀ *ᵥ A.row i =
          ∑ k : I, (↑P⁻¹ : Matrix I I ℂ) i k • (P.val * A * Q.val).row k := by
        ext j
        have h1 : ((↑P⁻¹ : Matrix I I ℂ) * (P.val * A * Q.val)) i j = (A * Q.val) i j := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinv, Matrix.one_mul]
        have h2 : (Q.valᵀ *ᵥ A.row i) j = (A * Q.val) i j := by
          simp [mulVec, dotProduct, Matrix.row, Matrix.mul_apply, mul_comm]
        rw [h2, ← h1]
        simp [Matrix.row, Matrix.mul_apply]
      rw [hrow]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (row_mem_jointRowSpan hmemM k)
  rw [hmap]
  have hQinj : Function.Injective Q.valᵀ.mulVecLin := by
    apply mulVec_injective_iff_isUnit.mpr
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit)
  exact finrank_map_inj hQinj _

theorem finrank_jointRowSpan_submatrixSpace_equiv {I J I' J' : Type}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (L : Submodule ℂ (Matrix I J ℂ)) (r : I' ≃ I) (c : J' ≃ J) :
    finrank ℂ (jointRowSpan (submatrixSpace L r c)) = finrank ℂ (jointRowSpan L) := by
  let e : (J → ℂ) ≃ₗ[ℂ] (J' → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ c
  have heq : jointRowSpan (submatrixSpace L r c) = (jointRowSpan L).map e.toLinearMap := by
    apply le_antisymm
    · rw [jointRowSpan_le_iff]
      rintro _ ⟨A, hA, rfl⟩ i'
      refine ⟨A.row (r i'), row_mem_jointRowSpan hA (r i'), ?_⟩
      ext j'; rfl
    · rw [Submodule.map_le_iff_le_comap, jointRowSpan_le_iff]
      intro A hA i
      change e (A.row i) ∈ jointRowSpan (submatrixSpace L r c)
      have hsub_mem : A.submatrix r c ∈ submatrixSpace L r c := ⟨A, hA, rfl⟩
      have hmem : (A.submatrix r c).row (r.symm i) ∈ jointRowSpan (submatrixSpace L r c) :=
        row_mem_jointRowSpan hsub_mem (r.symm i)
      convert hmem using 1
      ext j'
      simp [e, Matrix.row]
  rw [heq]
  exact LinearEquiv.finrank_map_eq e _

private theorem rank_le_one_eq_vecMulVec {I J : Type} [Fintype I] [Fintype J]
    {A : Matrix I J ℂ} (hA : A.rank ≤ 1) :
    ∃ (u : I → ℂ) (f : J → ℂ), A = vecMulVec u f := by
  by_cases hz : A = 0
  · exact ⟨0, 0, by rw [hz]; ext i j; simp [vecMulVec]⟩
  obtain ⟨i₀, j₀, hne⟩ : ∃ i₀ j₀, A i₀ j₀ ≠ 0 := by
    by_contra! h
    exact hz (by ext i j; exact h i j)
  let u : I → ℂ := A.col j₀
  have hu_ne : u ≠ 0 := fun h => hne (congrFun h i₀)
  have hu_mem : u ∈ A.mulVecLin.range := by
    rw [range_mulVecLin]; exact Submodule.subset_span ⟨j₀, rfl⟩
  have hspan_eq : Submodule.span ℂ {u} = A.mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem]; exact hu_mem
    · rw [finrank_span_singleton hu_ne, finrank_range_mulVecLin]; exact hA
  have hcol : ∀ j : J, ∃ c : ℂ, A.col j = c • u := by
    intro j
    have hm : A.col j ∈ Submodule.span ℂ {u} := by
      rw [hspan_eq, range_mulVecLin]; exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨c, hc.symm⟩
  choose f hf using hcol
  refine ⟨u, f, ?_⟩
  ext i j
  have hij := congrFun (hf j) i
  simpa [vecMulVec_apply, Matrix.col, mul_comm] using hij

private theorem vecMulVec_mulVec {I J : Type} [Fintype J] (u : I → ℂ) (f x : J → ℂ) :
    vecMulVec u f *ᵥ x = (dotProduct f x) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (∑ j, f j * x j) (u i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem vecMulVec_add_rank_le_one {I J : Type} [Fintype I] [Fintype J]
    {u₁ u₂ : I → ℂ} {f₁ f₂ : J → ℂ}
    (hu : ∀ c₁ c₂ : ℂ, c₁ • u₁ + c₂ • u₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hf₁ : f₁ ≠ 0)
    (hr : (vecMulVec u₁ f₁ + vecMulVec u₂ f₂).rank ≤ 1) :
    ∃ c : ℂ, f₂ = c • f₁ := by
  by_contra hnot
  have hf_ind : ∀ c₁ c₂ : ℂ, c₁ • f₁ + c₂ • f₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hc
    by_cases hc₂ : c₂ = 0
    · rw [hc₂, zero_smul, add_zero] at hc
      exact ⟨(smul_eq_zero.mp hc).resolve_right hf₁, hc₂⟩
    · exfalso
      apply hnot
      refine ⟨-(c₁ / c₂), ?_⟩
      have h1 : c₂ • f₂ = (-c₁) • f₁ := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc
      have h2 := congrArg (fun v => c₂⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ hc₂, div_eq_mul_inv, mul_comm] using h2
  have exists_dual (a b : J → ℂ) (hab : ∀ c₁ c₂ : ℂ, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0) :
      ∃ x : J → ℂ, dotProduct a x ≠ 0 ∧ dotProduct b x = 0 := by
    have ha_not : a ∉ Submodule.span ℂ {b} := by
      intro hm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      have := (hab 1 (-c) (by rw [one_smul, neg_smul, ← hc, add_neg_cancel])).1
      exact one_ne_zero this
    have hlt_span : Submodule.span ℂ {b} < Submodule.span ℂ ({a, b} : Set (J → ℂ)) := by
      refine lt_of_le_of_ne (Submodule.span_mono (by intro z hz; simp_all)) ?_
      intro heq
      apply ha_not
      rw [heq]
      exact Submodule.subset_span (by simp)
    have hfin_lt : finrank ℂ (Submodule.span ℂ {b}) <
        finrank ℂ (Submodule.span ℂ ({a, b} : Set (J → ℂ))) :=
      Submodule.finrank_lt_finrank_of_lt hlt_span
    have h1 := finrank_dotAnnihilator_add (Submodule.span ℂ {b})
    have h2 := finrank_dotAnnihilator_add (Submodule.span ℂ ({a, b} : Set (J → ℂ)))
    have hle_ann : dotAnnihilator (Submodule.span ℂ ({a, b} : Set (J → ℂ))) ≤
        dotAnnihilator (Submodule.span ℂ {b}) :=
      fun x hx v hv => hx v (hlt_span.le hv)
    have hlt_ann : dotAnnihilator (Submodule.span ℂ ({a, b} : Set (J → ℂ))) <
        dotAnnihilator (Submodule.span ℂ {b}) :=
      lt_of_le_of_ne hle_ann (fun heq => by rw [heq] at h2; omega)
    obtain ⟨x, hx_mem, hx_not⟩ := exists_mem_notMem_of_lt hlt_ann
    have hbx : dotProduct b x = 0 := by
      rw [dotProduct_comm]
      exact hx_mem b (Submodule.subset_span rfl)
    have hax : dotProduct a x ≠ 0 := by
      intro haz
      apply hx_not
      intro v hv
      rw [Submodule.mem_span_pair] at hv
      obtain ⟨c₁, c₂, rfl⟩ := hv
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm x a,
        dotProduct_comm x b, haz, hbx]
      simp
    exact ⟨x, hax, hbx⟩
  obtain ⟨x₁, hx₁a, hx₁b⟩ := exists_dual f₁ f₂ hf_ind
  obtain ⟨x₂, hx₂b, hx₂a⟩ := exists_dual f₂ f₁ (fun c₁ c₂ h => (hf_ind c₂ c₁ (by rwa [add_comm])).symm)
  set M := vecMulVec u₁ f₁ + vecMulVec u₂ f₂
  have hM1 : M *ᵥ x₁ = (dotProduct f₁ x₁) • u₁ := by
    rw [add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hx₁b, zero_smul, add_zero]
  have hM2 : M *ᵥ x₂ = (dotProduct f₂ x₂) • u₂ := by
    rw [add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hx₂a, zero_smul, zero_add]
  have hu1_mem : u₁ ∈ M.mulVecLin.range := by
    refine ⟨(dotProduct f₁ x₁)⁻¹ • x₁, ?_⟩
    rw [mulVecLin_apply, mulVec_smul, hM1, smul_smul, inv_mul_cancel₀ hx₁a, one_smul]
  have hu2_mem : u₂ ∈ M.mulVecLin.range := by
    refine ⟨(dotProduct f₂ x₂)⁻¹ • x₂, ?_⟩
    rw [mulVecLin_apply, mulVec_smul, hM2, smul_smul, inv_mul_cancel₀ hx₂b, one_smul]
  let g : Fin 2 → (I → ℂ) := ![u₁, u₂]
  have hg_ind : LinearIndependent ℂ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have hpair := hu (c 0) (c 1) (by simpa [g] using hc)
    intro k; fin_cases k <;> [exact hpair.1; exact hpair.2]
  have hle : Submodule.span ℂ (Set.range g) ≤ M.mulVecLin.range := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simpa [g]
  have hfin := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hg_ind, Fintype.card_fin, finrank_range_mulVecLin] at hfin
  omega

/-- A rank-one matrix space with varying images (`dim image >= 2`) has 1D joint row span. -/
theorem rank_one_varying_images_rowSpan {I J : Type} [Fintype I] [Fintype J]
    (Q : Submodule ℂ (Matrix I J ℂ))
    (hr : maxRank Q ≤ 1) (hvar : 2 ≤ finrank ℂ (imageSubspace Q ⊤)) :
    finrank ℂ (jointRowSpan Q) ≤ 1 := by
  have exists_two : ∃ (u₁ u₂ : I → ℂ) (f₁ f₂ : J → ℂ),
      vecMulVec u₁ f₁ ∈ Q ∧ vecMulVec u₂ f₂ ∈ Q ∧
      f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      (∀ c₁ c₂ : ℂ, c₁ • u₁ + c₂ • u₂ = 0 → c₁ = 0 ∧ c₂ = 0) := by
    have hQne : Q ≠ ⊥ := by
      intro hbot
      have : imageSubspace Q ⊤ = ⊥ := by
        rw [hbot, eq_bot_iff, imageSubspace_le_iff]
        intro A hA _ _; rw [(Submodule.mem_bot ℂ).mp hA, zero_mulVec]; exact Submodule.zero_mem _
      rw [this, finrank_bot] at hvar
      omega
    obtain ⟨A₁, hA₁, hA₁ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQne
    obtain ⟨u₁, f₁, rfl⟩ := rank_le_one_eq_vecMulVec (maxRank_le_iff.mp hr A₁ hA₁)
    have hu₁_ne : u₁ ≠ 0 := fun h => hA₁ne (by rw [h]; ext i j; simp [vecMulVec_apply])
    have hf₁_ne : f₁ ≠ 0 := fun h => hA₁ne (by rw [h]; ext i j; simp [vecMulVec_apply])
    have hnot : ¬ imageSubspace Q ⊤ ≤ Submodule.span ℂ {u₁} := by
      intro hle
      have hfin := Submodule.finrank_mono hle
      rw [finrank_span_singleton hu₁_ne] at hfin
      omega
    rw [imageSubspace_le_iff] at hnot
    push Not at hnot
    obtain ⟨A₂, hA₂, x₂, _, hnot_mem⟩ := hnot
    obtain ⟨u₂, f₂, rfl⟩ := rank_le_one_eq_vecMulVec (maxRank_le_iff.mp hr A₂ hA₂)
    have hu₂_not : u₂ ∉ Submodule.span ℂ {u₁} := by
      intro hm
      apply hnot_mem
      rw [vecMulVec_mulVec]
      exact Submodule.smul_mem _ _ hm
    have hf₂_ne : f₂ ≠ 0 := by
      intro hz
      apply hnot_mem
      have : vecMulVec u₂ f₂ *ᵥ x₂ = 0 := by rw [hz]; ext i; simp [mulVec, dotProduct, vecMulVec_apply]
      rw [this]; exact Submodule.zero_mem _
    refine ⟨u₁, u₂, f₁, f₂, hA₁, hA₂, hf₁_ne, hf₂_ne, ?_⟩
    intro c₁ c₂ hc
    by_cases hc₂ : c₂ = 0
    · rw [hc₂, zero_smul, add_zero] at hc
      exact ⟨(smul_eq_zero.mp hc).resolve_right hu₁_ne, hc₂⟩
    · exfalso
      apply hu₂_not
      rw [Submodule.mem_span_singleton]
      refine ⟨-(c₁ / c₂), ?_⟩
      have h1 : c₂ • u₂ = (-c₁) • u₁ := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc
      have h2 := congrArg (fun v => c₂⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ hc₂, div_eq_mul_inv, mul_comm] using h2.symm
  obtain ⟨u₁, u₂, f₁, f₂, hM₁, hM₂, hf₁, hf₂, hu_ind⟩ := exists_two
  obtain ⟨c₂, hc₂⟩ := vecMulVec_add_rank_le_one hu_ind hf₁
    (maxRank_le_iff.mp hr _ (Q.add_mem hM₁ hM₂))
  have hle : jointRowSpan Q ≤ Submodule.span ℂ {f₁} := by
    rw [jointRowSpan_le_iff]
    intro A hA i
    obtain ⟨u, f, rfl⟩ := rank_le_one_eq_vecMulVec (maxRank_le_iff.mp hr A hA)
    have hrow : (vecMulVec u f).row i = u i • f := by
      ext j; simp [Matrix.row, vecMulVec_apply]
    rw [hrow]
    by_cases hu0 : u = 0
    · simp [hu0]
    by_cases hdep1 : ∀ a b : ℂ, a • u₁ + b • u = 0 → a = 0 ∧ b = 0
    · obtain ⟨c, rfl⟩ := vecMulVec_add_rank_le_one hdep1 hf₁
        (maxRank_le_iff.mp hr _ (Q.add_mem hM₁ hA))
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · push Not at hdep1
      obtain ⟨a, b, hab, hne⟩ := hdep1
      have hdep2 : ∀ a' b' : ℂ, a' • u₂ + b' • u = 0 → a' = 0 ∧ b' = 0 := by
        intro a' b' hab'
        have hb_ne : b ≠ 0 := by
          intro hb0
          rw [hb0, zero_smul, add_zero] at hab
          have hu₁_ne : u₁ ≠ 0 := fun h => by
            have := (hu_ind 1 0 (by simp [h])).1; exact one_ne_zero this
          exact hne (smul_eq_zero.mp hab |>.resolve_right hu₁_ne) hb0
        have hu_eq : u = (-(a / b)) • u₁ := by
          have h1 : b • u = (-a) • u₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
          have h2 := congrArg (fun v => b⁻¹ • v) h1
          simpa [smul_smul, inv_mul_cancel₀ hb_ne, div_eq_mul_inv, mul_comm] using h2
        have ha_ne : a ≠ 0 := fun ha0 => hu0 (by rw [hu_eq, ha0, zero_div, neg_zero, zero_smul])
        rw [hu_eq, smul_smul, add_comm] at hab'
        have hpair := hu_ind (b' * -(a / b)) a' hab'
        have hb'0 : b' = 0 := by
          have hne' : -(a / b) ≠ 0 := neg_ne_zero.mpr (div_ne_zero ha_ne hb_ne)
          exact (mul_eq_zero.mp hpair.1).resolve_right hne'
        exact ⟨hpair.2, hb'0⟩
      obtain ⟨c, rfl⟩ := vecMulVec_add_rank_le_one hdep2 hf₂
        (maxRank_le_iff.mp hr _ (Q.add_mem hM₂ hA))
      rw [hc₂]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  exact (Submodule.finrank_mono hle).trans (by rw [finrank_span_singleton hf₁])

/-- Second unit of loss helper: a matrix space of max rank 2 and compression rank 3
has joint row span of dimension at most 3. -/
theorem rank_two_compression_three_rowSpan {I J : Type} [Fintype I] [Fintype J]
    (L : Submodule ℂ (Matrix I J ℂ))
    (hmax : maxRank L = 2) (hcr : compressionRank L = 3) :
    finrank ℂ (jointRowSpan L) ≤ 3 := by
  obtain ⟨A₀, hA₀, hA₀r⟩ := exists_rank_eq_maxRank L
  obtain ⟨L', hpiv, hmax', hcr', eI, eJ, Pu, Qu, hL'_eq⟩ :=
    exists_pivot_transform L hA₀ 2 (hA₀r.trans hmax)
  have hrow_eq : finrank ℂ (jointRowSpan L') = finrank ℂ (jointRowSpan L) := by
    rw [hL'_eq, finrank_jointRowSpan_mulSpace_units, finrank_jointRowSpan_submatrixSpace_equiv]
  rw [← hrow_eq]
  have hmax_le : maxRank L' ≤ 2 := by rw [hmax', hmax]
  have hcr3 : compressionRank L' = 3 := by rw [hcr', hcr]
  have hsum := maxRank_Q_add_R_le hpiv hmax_le
  have hQle := compressionRank_le_add_Q hpiv hmax_le
  have hRle := compressionRank_le_add_R hpiv hmax_le
  have hQpos : 0 < maxRank (QSpace L') := by
    by_contra h0
    have hq0 : maxRank (QSpace L') = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    have hc0 : compressionRank (QSpace L') = 0 := by
      rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact hq0
    omega
  have hRpos : 0 < maxRank (RSpace L') := by
    by_contra h0
    have hr0 : maxRank (RSpace L') = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    have hc0 : compressionRank (RSpace L') = 0 := by
      rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact hr0
    omega
  have hQ1 : maxRank (QSpace L') = 1 := by omega
  have hR1 : maxRank (RSpace L') = 1 := by omega
  have hvar : 2 ≤ finrank ℂ (imageSubspace (QSpace L') ⊤) := by
    by_contra! hlt
    have hdim1 : finrank ℂ (imageSubspace (QSpace L') ⊤) = 1 := by
      have hpos : 0 < finrank ℂ (imageSubspace (QSpace L') ⊤) := by
        obtain ⟨Q₀, hQ₀, hQ₀r⟩ := exists_rank_eq_maxRank (QSpace L')
        rw [hQ1] at hQ₀r
        have hle : Q₀.mulVecLin.range ≤ imageSubspace (QSpace L') ⊤ := by
          rintro _ ⟨x, rfl⟩; exact mulVec_mem_imageSubspace hQ₀ Submodule.mem_top
        have := Submodule.finrank_mono hle
        rw [finrank_range_mulVecLin, hQ₀r] at this
        omega
      omega
    set D : Submodule ℂ (Fin 2 → ℂ) := imageSubspace (QSpace L') ⊤
    have hD_ne : D ≠ ⊥ := fun h => by rw [h, finrank_bot] at hdim1; omega
    obtain ⟨v, hvD, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD_ne
    have hD_span : D = Submodule.span ℂ {v} := by
      apply (Submodule.eq_of_le_of_finrank_le _ _).symm
      · rw [Submodule.span_singleton_le_iff_mem]; exact hvD
      · rw [finrank_span_singleton hv_ne, hdim1]
    obtain ⟨Q₀, hQ₀_mem, hB₀r⟩ := exists_rank_eq_maxRank (QSpace L')
    obtain ⟨B₀, hB₀, rfl⟩ := Submodule.mem_map.mp hQ₀_mem
    change B₀.toBlocks₁₂.rank = maxRank (QSpace L') at hB₀r
    rw [hQ1] at hB₀r
    have hQ₀_ne : B₀.toBlocks₁₂ ≠ 0 := fun h => by rw [h, rank_zero] at hB₀r; omega
    obtain ⟨w, hw_ne⟩ : ∃ w, B₀.toBlocks₁₂ *ᵥ w ≠ 0 := by
      by_contra! h; apply hQ₀_ne; ext i j; simpa [mulVec_single] using congrFun (h (Pi.single j 1)) i
    have hB₀Q : B₀.toBlocks₁₂ ∈ QSpace L' := ⟨B₀, hB₀, rfl⟩
    have hw_mem : B₀.toBlocks₁₂ *ᵥ w ∈ Submodule.span ℂ {v} := by
      rw [← hD_span]; exact mulVec_mem_imageSubspace hB₀Q Submodule.mem_top
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hw_mem
    have hc₀_ne : c₀ ≠ 0 := fun h => hw_ne (by rw [← hc₀, h, zero_smul])
    have hRv : ∀ B ∈ L', B.toBlocks₂₁ *ᵥ v = 0 := by
      intro B hB
      have hBQ : B.toBlocks₁₂ ∈ QSpace L' := ⟨B, hB, rfl⟩
      have hQw : B.toBlocks₁₂ *ᵥ w ∈ Submodule.span ℂ {v} := by
        rw [← hD_span]; exact mulVec_mem_imageSubspace hBQ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hQw
      have hpoly : ∀ t : ℂ, c₀ + t * c ≠ 0 →
          (B₀.toBlocks₂₁ + t • B.toBlocks₂₁) *ᵥ v = 0 := by
        intro t ht
        have hRQ := (block_schur_identities hpiv hmax_le (L'.add_mem hB₀ (L'.smul_mem t hB))).1
        have h0 := congrArg (fun M => M *ᵥ w) hRQ
        rw [zero_mulVec, ← mulVec_mulVec] at h0
        have hQw_t : (B₀ + t • B).toBlocks₁₂ *ᵥ w = (c₀ + t * c) • v := by
          change (B₀.toBlocks₁₂ + t • B.toBlocks₁₂) *ᵥ w = _
          rw [add_mulVec, smul_mulVec, ← hc₀, ← hc, smul_smul, ← add_smul]
        rw [hQw_t, mulVec_smul] at h0
        exact (smul_eq_zero.mp h0).resolve_left ht
      ext i
      let p : Polynomial ℂ :=
        Polynomial.C ((B₀.toBlocks₂₁ *ᵥ v) i) + Polynomial.X * Polynomial.C ((B.toBlocks₂₁ *ᵥ v) i)
      have hp0 : p = 0 := by
        apply poly_eq_zero_of_finite_exc p (if c = 0 then ∅ else {-(c₀ / c)})
        intro t ht
        have hne : c₀ + t * c ≠ 0 := by
          by_cases hc0 : c = 0
          · simpa [hc0] using hc₀_ne
          · simp only [hc0, ite_false, Finset.mem_singleton] at ht
            intro hz
            apply ht
            have : t * c = -c₀ := eq_neg_of_add_eq_zero_right hz
            field_simp [hc0]
            linear_combination this
        have hval := congrFun (hpoly t hne) i
        simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hval
        linear_combination hval
      have hcoeff := congrArg (fun q => q.coeff 1) hp0
      have h1 : p.coeff 1 = (B.toBlocks₂₁ *ᵥ v) i := by
        dsimp only [p]
        rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul, Polynomial.coeff_C]
        simp
      rw [h1, Polynomial.coeff_zero] at hcoeff
      exact hcoeff
    obtain ⟨R₁, hR₁_mem, hB₁r⟩ := exists_rank_eq_maxRank (RSpace L')
    obtain ⟨B₁, hB₁, rfl⟩ := Submodule.mem_map.mp hR₁_mem
    change B₁.toBlocks₂₁.rank = maxRank (RSpace L') at hB₁r
    rw [hR1] at hB₁r
    have hR₁_ne : B₁.toBlocks₂₁ ≠ 0 := fun h => by rw [h, rank_zero] at hB₁r; omega
    obtain ⟨i₁, j₁, hR₁_ij⟩ : ∃ i₁ j₁, B₁.toBlocks₂₁ i₁ j₁ ≠ 0 := by
      by_contra! h; apply hR₁_ne; ext i j; exact h i j
    have hB₁Q : B₁.toBlocks₁₂ ∈ QSpace L' := ⟨B₁, hB₁, rfl⟩
    have hB₁Qw : B₁.toBlocks₁₂ *ᵥ w ∈ Submodule.span ℂ {v} := by
      rw [← hD_span]; exact mulVec_mem_imageSubspace hB₁Q Submodule.mem_top
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hB₁Qw
    let q₁ : Polynomial ℂ := Polynomial.C c₀ + Polynomial.X * Polynomial.C c₁
    let q₂ : Polynomial ℂ := Polynomial.C (B₀.toBlocks₂₁ i₁ j₁) + Polynomial.X * Polynomial.C (B₁.toBlocks₂₁ i₁ j₁)
    have hq₁_ne : q₁ ≠ 0 := fun h => hc₀_ne (by simpa [q₁] using congrArg (fun q => q.coeff 0) h)
    have hq₂_ne : q₂ ≠ 0 := fun h => hR₁_ij (by
      have hc := congrArg (fun q => q.coeff 1) h
      have h1 : q₂.coeff 1 = B₁.toBlocks₂₁ i₁ j₁ := by
        dsimp only [q₂]
        rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul, Polynomial.coeff_C]
        simp
      rwa [h1, Polynomial.coeff_zero] at hc)
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℂ, (q₁ * q₂).eval s₀ ≠ 0 := by
      by_contra! h; exact mul_ne_zero hq₁_ne hq₂_ne (poly_eq_zero_of_finite_exc _ ∅ fun t _ => h t)
    rw [Polynomial.eval_mul] at hs₀
    let Bs := B₀ + s₀ • B₁
    have hBs : Bs ∈ L' := L'.add_mem hB₀ (L'.smul_mem s₀ hB₁)
    let cs : ℂ := c₀ + s₀ * c₁
    have hcs_ne : cs ≠ 0 := by
      have hne := left_ne_zero_of_mul hs₀
      simp only [q₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at hne
      intro hcs0
      apply hne
      linear_combination hcs0
    have hBs_Qw : Bs.toBlocks₁₂ *ᵥ w = cs • v := by
      change (B₀.toBlocks₁₂ + s₀ • B₁.toBlocks₁₂) *ᵥ w = _
      rw [add_mulVec, smul_mulVec, ← hc₀, ← hc₁, smul_smul, ← add_smul]
    have hBs_Rne : Bs.toBlocks₂₁ ≠ 0 := by
      intro hz
      have hij : Bs.toBlocks₂₁ i₁ j₁ = 0 := by rw [hz]; rfl
      have hne : q₂.eval s₀ ≠ 0 := right_ne_zero_of_mul hs₀
      simp only [q₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Matrix.toBlocks₂₁, Matrix.of_apply] at hne
      apply hne
      simpa [Bs, Matrix.toBlocks₂₁] using hij
    have hBs_ker : LinearMap.ker Bs.toBlocks₂₁.mulVecLin = D := by
      have hle : D ≤ LinearMap.ker Bs.toBlocks₂₁.mulVecLin := by
        rw [hD_span, Submodule.span_singleton_le_iff_mem]
        exact hRv Bs hBs
      have hrk_pos : 0 < Bs.toBlocks₂₁.rank := by
        by_contra h0
        have hr0 : Bs.toBlocks₂₁.rank = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
        have : Bs.toBlocks₂₁ = 0 := by
          have hrg : Bs.toBlocks₂₁.mulVecLin.range = ⊥ := by
            rw [← Submodule.finrank_eq_zero, finrank_range_mulVecLin]; exact hr0
          ext i j
          have hv : Bs.toBlocks₂₁ *ᵥ Pi.single j 1 ∈ Bs.toBlocks₂₁.mulVecLin.range := ⟨_, rfl⟩
          rw [hrg, Submodule.mem_bot] at hv
          simpa [mulVec_single] using congrFun hv i
        exact hBs_Rne this
      have hnull := LinearMap.finrank_range_add_finrank_ker Bs.toBlocks₂₁.mulVecLin
      rw [finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at hnull
      exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
    have hPv : ∀ B ∈ L', B.toBlocks₁₁ *ᵥ v ∈ D := by
      intro B hB
      have hBQ : B.toBlocks₁₂ ∈ QSpace L' := ⟨B, hB, rfl⟩
      have hBQw : B.toBlocks₁₂ *ᵥ w ∈ Submodule.span ℂ {v} := by
        rw [← hD_span]; exact mulVec_mem_imageSubspace hBQ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hBQw
      have hcub_eval : ∀ t : ℂ, cs + t * c ≠ 0 →
          (Bs.toBlocks₂₁ + t • B.toBlocks₂₁) *ᵥ ((Bs.toBlocks₁₁ + t • B.toBlocks₁₁) *ᵥ v) = 0 := by
        intro t ht
        have hRPQ := (block_schur_identities hpiv hmax_le (L'.add_mem hBs (L'.smul_mem t hB))).2
        have h0 := congrArg (fun M => M *ᵥ w) hRPQ
        rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at h0
        have hQw_t : (Bs + t • B).toBlocks₁₂ *ᵥ w = (cs + t * c) • v := by
          change (Bs.toBlocks₁₂ + t • B.toBlocks₁₂) *ᵥ w = _
          rw [add_mulVec, smul_mulVec, hBs_Qw, ← hc, smul_smul, ← add_smul]
        rw [hQw_t, mulVec_smul, mulVec_smul] at h0
        exact (smul_eq_zero.mp h0).resolve_left ht
      have hcoeff01 : Bs.toBlocks₂₁ *ᵥ (Bs.toBlocks₁₁ *ᵥ v) = 0 ∧
          Bs.toBlocks₂₁ *ᵥ (B.toBlocks₁₁ *ᵥ v) + B.toBlocks₂₁ *ᵥ (Bs.toBlocks₁₁ *ᵥ v) = 0 := by
        have hcoord (i : Fin (Fintype.card I - 2)) :
            (Bs.toBlocks₂₁ *ᵥ (Bs.toBlocks₁₁ *ᵥ v)) i = 0 ∧
            (Bs.toBlocks₂₁ *ᵥ (B.toBlocks₁₁ *ᵥ v)) i + (B.toBlocks₂₁ *ᵥ (Bs.toBlocks₁₁ *ᵥ v)) i = 0 := by
          let a0 := (Bs.toBlocks₂₁ *ᵥ (Bs.toBlocks₁₁ *ᵥ v)) i
          let a1 := (Bs.toBlocks₂₁ *ᵥ (B.toBlocks₁₁ *ᵥ v)) i + (B.toBlocks₂₁ *ᵥ (Bs.toBlocks₁₁ *ᵥ v)) i
          let a2 := (B.toBlocks₂₁ *ᵥ (B.toBlocks₁₁ *ᵥ v)) i
          let p : Polynomial ℂ :=
            Polynomial.C a0 + Polynomial.X * Polynomial.C a1 + Polynomial.X ^ 2 * Polynomial.C a2
          have hp0 : p = 0 := by
            apply poly_eq_zero_of_finite_exc p (if c = 0 then ∅ else {-(cs / c)})
            intro t ht
            have hne : cs + t * c ≠ 0 := by
              by_cases hc0 : c = 0
              · simpa [hc0] using hcs_ne
              · simp only [hc0, ite_false, Finset.mem_singleton] at ht
                intro hz; apply ht
                have : t * c = -cs := eq_neg_of_add_eq_zero_right hz
                field_simp [hc0]; linear_combination this
            have hv0 := congrFun (hcub_eval t hne) i
            simp only [add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv0
            simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_pow, a0, a1, a2]
            linear_combination hv0
          have h0_eq : p.coeff 0 = a0 := by
            simp [p, Polynomial.coeff_C, pow_two, mul_assoc]
          have h1_eq : p.coeff 1 = a1 := by
            simp [p, Polynomial.coeff_C, pow_two, mul_assoc]
          rw [hp0, Polynomial.coeff_zero] at h0_eq h1_eq
          exact ⟨h0_eq.symm, h1_eq.symm⟩
        exact ⟨funext fun i => (hcoord i).1, funext fun i => (hcoord i).2⟩
      have hPsv_D : Bs.toBlocks₁₁ *ᵥ v ∈ D := by
        rw [← hBs_ker]; exact hcoeff01.1
      have hBPsv : B.toBlocks₂₁ *ᵥ (Bs.toBlocks₁₁ *ᵥ v) = 0 := by
        rw [hD_span, Submodule.mem_span_singleton] at hPsv_D
        obtain ⟨k, hk⟩ := hPsv_D
        rw [← hk, mulVec_smul, hRv B hB, smul_zero]
      have hBsPv : Bs.toBlocks₂₁ *ᵥ (B.toBlocks₁₁ *ᵥ v) = 0 := by
        have h := hcoeff01.2
        rw [hBPsv, add_zero] at h
        exact h
      rw [← hBs_ker]
      exact hBsPv
    let proj1 : (Fin 2 ⊕ Fin (Fintype.card J - 2) → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := {
      toFun := fun x => fun i => x (Sum.inl i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    let U : Submodule ℂ (Fin 2 ⊕ Fin (Fintype.card J - 2) → ℂ) := D.comap proj1
    have hproj1_surj : Function.Surjective proj1 := fun y => ⟨Sum.elim y 0, rfl⟩
    let qU := (Submodule.mkQ D).comp proj1
    have hqU_surj : Function.Surjective qU := (Submodule.mkQ_surjective D).comp hproj1_surj
    have hqU_ker : LinearMap.ker qU = U := by
      ext x; simp [qU, U, LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hU_codim : Fintype.card (Fin 2 ⊕ Fin (Fintype.card J - 2)) - finrank ℂ U = 1 := by
      have hnull := LinearMap.finrank_range_add_finrank_ker qU
      rw [LinearMap.range_eq_top.mpr hqU_surj, finrank_top, hqU_ker, Module.finrank_pi] at hnull
      have hqD := Submodule.finrank_quotient_add_finrank D
      rw [hdim1, Module.finrank_pi, Fintype.card_fin] at hqD
      omega
    let embD : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 ⊕ Fin (Fintype.card I - 2) → ℂ) := {
      toFun := fun y => Sum.elim y 0
      map_add' := fun _ _ => by ext (i | i) <;> simp
      map_smul' := fun _ _ => by ext (i | i) <;> simp
    }
    have him : imageSubspace L' U ≤ D.map embD := by
      rw [imageSubspace_le_iff]
      intro B hB x hx
      have hx1 : (fun i : Fin 2 => x (Sum.inl i)) ∈ D := hx
      rw [hD_span, Submodule.mem_span_singleton] at hx1
      obtain ⟨c, hc⟩ := hx1
      have hS : B.toBlocks₂₂ = 0 := block_lower_right_zero hpiv hmax_le hB
      let x2 : Fin (Fintype.card J - 2) → ℂ := fun j => x (Sum.inr j)
      have htop : B.toBlocks₁₁ *ᵥ (fun i => x (Sum.inl i)) + B.toBlocks₁₂ *ᵥ x2 ∈ D := by
        apply D.add_mem
        · rw [← hc, mulVec_smul]; exact D.smul_mem c (hPv B hB)
        · have hBQ : B.toBlocks₁₂ ∈ QSpace L' := ⟨B, hB, rfl⟩
          exact mulVec_mem_imageSubspace hBQ Submodule.mem_top
      refine ⟨_, htop, ?_⟩
      ext (i | i)
      · simp [embD, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, x2]
      · have hR0 : (B.toBlocks₂₁ *ᵥ (fun k => x (Sum.inl k))) i = 0 := by
          rw [← hc, mulVec_smul, hRv B hB, smul_zero]; rfl
        have hS0 : (B.toBlocks₂₂ *ᵥ x2) i = 0 := by rw [hS, zero_mulVec]; rfl
        have hsum0 : (B.toBlocks₂₁ *ᵥ (fun k => x (Sum.inl k))) i + (B.toBlocks₂₂ *ᵥ x2) i = 0 := by
          rw [hR0, hS0, add_zero]
        simpa [embD, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
          x2] using hsum0.symm
    have him_dim : finrank ℂ (imageSubspace L' U) ≤ 1 :=
      (Submodule.finrank_mono him).trans ((Submodule.finrank_map_le _ _).trans (by rw [hdim1]))
    have hcost : compressionCost L' U ≤ 2 := by
      unfold compressionCost; omega
    have hle := (compressionRank_le L' U).trans hcost
    omega
  have hQrow := rank_one_varying_images_rowSpan (QSpace L') (by omega) hvar
  let e1 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 ⊕ Fin (Fintype.card J - 2) → ℂ) := {
    toFun := fun x => Sum.elim x 0
    map_add' := fun _ _ => by ext (i | i) <;> simp
    map_smul' := fun _ _ => by ext (i | i) <;> simp
  }
  let e2 : (Fin (Fintype.card J - 2) → ℂ) →ₗ[ℂ] (Fin 2 ⊕ Fin (Fintype.card J - 2) → ℂ) := {
    toFun := fun x => Sum.elim 0 x
    map_add' := fun _ _ => by ext (i | i) <;> simp
    map_smul' := fun _ _ => by ext (i | i) <;> simp
  }
  have hle_row : jointRowSpan L' ≤
      (⊤ : Submodule ℂ (Fin 2 → ℂ)).map e1 ⊔ (jointRowSpan (QSpace L')).map e2 := by
    rw [jointRowSpan_le_iff]
    intro B hB i
    have hS : B.toBlocks₂₂ = 0 := block_lower_right_zero hpiv hmax_le hB
    cases i with
    | inl i =>
      have hdecomp : B.row (Sum.inl i) =
          e1 (B.toBlocks₁₁.row i) + e2 (B.toBlocks₁₂.row i) := by
        ext (j | j) <;> simp [e1, e2, Matrix.row, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]
      rw [hdecomp]
      have hQmem : B.toBlocks₁₂ ∈ QSpace L' := ⟨B, hB, rfl⟩
      exact Submodule.add_mem_sup ⟨_, Submodule.mem_top, rfl⟩
        ⟨B.toBlocks₁₂.row i, row_mem_jointRowSpan hQmem i, rfl⟩
    | inr i =>
      have hdecomp : B.row (Sum.inr i) = e1 (B.toBlocks₂₁.row i) := by
        ext (j | j)
        · simp [e1, Matrix.row, Matrix.toBlocks₂₁]
        · have hij : B.toBlocks₂₂ i j = 0 := by rw [hS]; rfl
          simpa [e1, Matrix.row, Matrix.toBlocks₂₂] using hij
      rw [hdecomp]
      exact Submodule.mem_sup_left ⟨_, Submodule.mem_top, rfl⟩
  have hfin := Submodule.finrank_mono hle_row
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    ((⊤ : Submodule ℂ (Fin 2 → ℂ)).map e1) ((jointRowSpan (QSpace L')).map e2)
  have hd1 : finrank ℂ ((⊤ : Submodule ℂ (Fin 2 → ℂ)).map e1) ≤ 2 :=
    (Submodule.finrank_map_le _ _).trans (by rw [finrank_top, Module.finrank_pi, Fintype.card_fin])
  have hd2 : finrank ℂ ((jointRowSpan (QSpace L')).map e2) ≤ 1 :=
    (Submodule.finrank_map_le _ _).trans hQrow
  omega

/-- Second unit of loss, rank-4 case: `maxRank L = 4` implies `compressionRank L <= 6`. -/
theorem rank_four_compression_le_six {I J : Type} [Fintype I] [Fintype J]
    (L : Submodule ℂ (Matrix I J ℂ)) (hmax : maxRank L = 4) :
    compressionRank L ≤ 6 := by
  have hle7 := compressionRank_le_two_mul_maxRank_sub_one 4 (by omega) L hmax
  by_contra! hgt
  have hcr7 : compressionRank L = 7 := by omega
  obtain ⟨A₀, hA₀, hA₀r⟩ := exists_rank_eq_maxRank L
  obtain ⟨L', hpiv, hmax', hcr', _⟩ := exists_pivot_transform L hA₀ 4 (hA₀r.trans hmax)
  have hmax_le : maxRank L' ≤ 4 := by rw [hmax', hmax]
  have hcr7' : compressionRank L' = 7 := by rw [hcr', hcr7]
  have hsum := maxRank_Q_add_R_le hpiv hmax_le
  have hQle := compressionRank_le_add_Q hpiv hmax_le
  have hRle := compressionRank_le_add_R hpiv hmax_le
  have hQcr : 3 ≤ compressionRank (QSpace L') := by omega
  have hRcr : 3 ≤ compressionRank (RSpace L') := by omega
  have hQrk_ge2 : 2 ≤ maxRank (QSpace L') := by
    by_contra! hlt
    rcases (show maxRank (QSpace L') = 0 ∨ maxRank (QSpace L') = 1 by omega) with h0 | h1
    · have : compressionRank (QSpace L') = 0 := by
        rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact h0
      omega
    · have := compressionRank_eq_one_of_maxRank_eq_one (QSpace L') h1; omega
  have hRrk_ge2 : 2 ≤ maxRank (RSpace L') := by
    by_contra! hlt
    rcases (show maxRank (RSpace L') = 0 ∨ maxRank (RSpace L') = 1 by omega) with h0 | h1
    · have : compressionRank (RSpace L') = 0 := by
        rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact h0
      omega
    · have := compressionRank_eq_one_of_maxRank_eq_one (RSpace L') h1; omega
  have hQ2 : maxRank (QSpace L') = 2 := by omega
  have hR2 : maxRank (RSpace L') = 2 := by omega
  have hRcr3 : compressionRank (RSpace L') = 3 := by
    have hle := compressionRank_le_two_mul_maxRank_sub_one 2 (by omega) (RSpace L') hR2
    omega
  have hRrow := rank_two_compression_three_rowSpan (RSpace L') hR2 hRcr3
  have hann := finrank_dotAnnihilator_add (jointRowSpan (RSpace L'))
  rw [Fintype.card_fin] at hann
  have hann_pos : 0 < finrank ℂ (dotAnnihilator (jointRowSpan (RSpace L'))) := by omega
  have hann_ne : dotAnnihilator (jointRowSpan (RSpace L')) ≠ ⊥ :=
    fun h => by rw [h, finrank_bot] at hann_pos; omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann_ne
  have hRv₀ : ∀ B ∈ L', B.toBlocks₂₁ *ᵥ v₀ = 0 := by
    intro B hB
    ext i
    have hRmem : B.toBlocks₂₁ ∈ RSpace L' := ⟨B, hB, rfl⟩
    have h0 := hv₀_mem (B.toBlocks₂₁.row i) (row_mem_jointRowSpan hRmem i)
    rw [dotProduct_comm] at h0
    exact h0
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span ℂ {v₀})
  have hWdim : finrank ℂ W = 3 := by
    have hsumW := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_singleton hv₀_ne, Module.finrank_pi, Fintype.card_fin] at hsumW
    omega
  obtain ⟨pW, _, hpW_ker⟩ := exists_proj_of_isCompl hW.symm
  let eW : Fin (finrank ℂ W) ≃ Fin 3 := Fintype.equivOfCardEq (by simp [hWdim])
  let π : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    ((Module.finBasis ℂ W).reindex eW).equivFun.toLinearMap.comp pW
  have hπ_ker : LinearMap.ker π = Submodule.span ℂ {v₀} := by
    ext x
    change ((Module.finBasis ℂ W).reindex eW).equivFun (pW x) = 0 ↔ x ∈ Submodule.span ℂ {v₀}
    rw [EmbeddingLike.map_eq_zero_iff, ← LinearMap.mem_ker, hpW_ker]
  let Mπ : Matrix (Fin 3) (Fin 4) ℂ := Matrix.of fun i j => π (Pi.single j 1) i
  have hMπ_apply (x : Fin 4 → ℂ) : Mπ *ᵥ x = π x := by
    have hx : x = ∑ j : Fin 4, x j • Pi.single j (1 : ℂ) := by
      ext k; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    ext i
    simp [Mπ, mulVec, dotProduct, mul_comm]
  obtain ⟨R₀, hR₀_mem, hB₀r⟩ := exists_rank_eq_maxRank (RSpace L')
  obtain ⟨B₀, hB₀, rfl⟩ := Submodule.mem_map.mp hR₀_mem
  change B₀.toBlocks₂₁.rank = maxRank (RSpace L') at hB₀r
  rw [hR2] at hB₀r
  obtain ⟨r₀, c₀, hdet₀⟩ := rank_minor B₀.toBlocks₂₁
  have hMQ_le1 : ∀ B ∈ L', (Mπ * B.toBlocks₁₂).rank ≤ 1 := by
    intro B hB
    let RBs : Matrix (Fin B₀.toBlocks₂₁.rank) (Fin B₀.toBlocks₂₁.rank) ℂ := B.toBlocks₂₁.submatrix r₀ c₀
    let RB₀s : Matrix (Fin B₀.toBlocks₂₁.rank) (Fin B₀.toBlocks₂₁.rank) ℂ := B₀.toBlocks₂₁.submatrix r₀ c₀
    let Rpoly : Matrix (Fin B₀.toBlocks₂₁.rank) (Fin B₀.toBlocks₂₁.rank) (Polynomial ℂ) :=
      Matrix.of fun i j => Polynomial.C (RBs i j) + Polynomial.X * Polynomial.C (RB₀s i j)
    have hRpoly_ne : Rpoly.det ≠ 0 := by
      intro hz
      let Rpoly2 : Matrix (Fin B₀.toBlocks₂₁.rank) (Fin B₀.toBlocks₂₁.rank) (Polynomial ℂ) :=
        Matrix.of fun i j => Polynomial.C (RB₀s i j) + Polynomial.X * Polynomial.C (RBs i j)
      have h2_zero : Rpoly2.det = 0 := by
        apply poly_eq_zero_of_finite_exc _ {0}
        intro s hs
        rw [Finset.mem_singleton] at hs
        have hev1 : Rpoly.det.eval s⁻¹ = (RBs + s⁻¹ • RB₀s).det :=
          eval_det_add_X_smul RBs RB₀s s⁻¹
        have hev2 : Rpoly2.det.eval s = (RB₀s + s • RBs).det :=
          eval_det_add_X_smul RB₀s RBs s
        have hscale : RB₀s + s • RBs = s • (RBs + s⁻¹ • RB₀s) := by
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          rw [mul_add, mul_inv_cancel_left₀ hs, add_comm]
        rw [hev2, hscale, det_smul, ← hev1, hz, Polynomial.eval_zero, mul_zero]
      have h0 : Rpoly2.det.eval 0 = RB₀s.det := by
        dsimp only [Rpoly2]
        rw [eval_det_add_X_smul, zero_smul, add_zero]
      rw [h2_zero, Polynomial.eval_zero] at h0
      exact hdet₀ h0.symm
    by_contra! hgt1
    have hex2 : ∃ (r2 : Fin 2 → Fin 3) (c2 : Fin 2 → Fin (Fintype.card J - 4)),
        ((Mπ * B.toBlocks₁₂).submatrix r2 c2).det ≠ 0 := by
      let A := Mπ * B.toBlocks₁₂
      have h2le : 2 ≤ A.rank := hgt1
      obtain ⟨K, rf, hrf_inj, hrf_span, hrf_ind⟩ := exists_linearIndependent' ℂ A.row
      let _ : Fintype K := Fintype.ofInjective rf hrf_inj
      have hKcard : 2 ≤ Fintype.card K := by
        rw [← finrank_span_eq_card hrf_ind, hrf_span, finrank_span_range_row]
        exact h2le
      obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 2) (β := K) (by simpa)
      let r2 : Fin 2 → Fin 3 := rf ∘ e2
      let A2 := A.submatrix r2 id
      have hA2r : A2.rank = 2 := by
        have h := LinearIndependent.rank_matrix (M := A2) (hrf_ind.comp e2 e2.injective)
        simpa [Fintype.card_fin] using h
      obtain ⟨r', c', hdet'⟩ := rank_minor A2
      let e' : Fin 2 ≃ Fin A2.rank := Fintype.equivOfCardEq (by simp [hA2r])
      let r2' : Fin 2 → Fin 3 := r2 ∘ r' ∘ e'
      let c2' : Fin 2 → Fin (Fintype.card J - 4) := c' ∘ e'
      refine ⟨r2', c2', ?_⟩
      have heq : A.submatrix r2' c2' = (A2.submatrix r' c').submatrix e' e' := rfl
      rw [heq, det_submatrix_equiv_self]
      exact hdet'
    obtain ⟨r2, c2, hdet2⟩ := hex2
    let QBs : Matrix (Fin 2) (Fin 2) ℂ := (Mπ * B.toBlocks₁₂).submatrix r2 c2
    let QB₀s : Matrix (Fin 2) (Fin 2) ℂ := (Mπ * B₀.toBlocks₁₂).submatrix r2 c2
    let Q2poly : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
      Matrix.of fun i j => Polynomial.C (QBs i j) + Polynomial.X * Polynomial.C (QB₀s i j)
    have hQ2_zero : Q2poly.det = 0 := by
      apply poly_eq_zero_of_finite_exc _ Rpoly.det.roots.toFinset
      intro t ht
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hRpoly_ne] at ht
      let Bt := B + t • B₀
      have hBt : Bt ∈ L' := L'.add_mem hB (L'.smul_mem t hB₀)
      have hRdet : (Bt.toBlocks₂₁.submatrix r₀ c₀).det ≠ 0 := by
        have hev : Rpoly.det.eval t = (Bt.toBlocks₂₁.submatrix r₀ c₀).det :=
          eval_det_add_X_smul RBs RB₀s t
        rwa [← hev]
      have hRrk : 2 ≤ Bt.toBlocks₂₁.rank := by
        have e : (Bt.toBlocks₂₁.submatrix r₀ c₀).rank = 2 :=
          (rank_of_det_ne_zero hRdet).trans (by rw [Fintype.card_fin, hB₀r])
        exact e.symm.le.trans (rank_submatrix_le_of_finite_width _ _ _)
      have hker_dim : finrank ℂ (LinearMap.ker Bt.toBlocks₂₁.mulVecLin) ≤ 2 := by
        have hnull := LinearMap.finrank_range_add_finrank_ker Bt.toBlocks₂₁.mulVecLin
        rw [finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at hnull
        omega
      have hv₀_ker : v₀ ∈ LinearMap.ker Bt.toBlocks₂₁.mulVecLin := hRv₀ Bt hBt
      have hRQ := (block_schur_identities hpiv hmax_le hBt).1
      have hMQ_rg : (Mπ * Bt.toBlocks₁₂).mulVecLin.range ≤
          (LinearMap.ker Bt.toBlocks₂₁.mulVecLin).map π := by
        rintro _ ⟨x, rfl⟩
        refine ⟨Bt.toBlocks₁₂ *ᵥ x, ?_, ?_⟩
        · change Bt.toBlocks₂₁ *ᵥ (Bt.toBlocks₁₂ *ᵥ x) = 0
          rw [mulVec_mulVec, hRQ, zero_mulVec]
        · rw [← hMπ_apply, mulVecLin_apply, mulVec_mulVec]
      have hmap_dim : finrank ℂ ((LinearMap.ker Bt.toBlocks₂₁.mulVecLin).map π) ≤ 1 := by
        let g := π.domRestrict (LinearMap.ker Bt.toBlocks₂₁.mulVecLin)
        have hnull := LinearMap.finrank_range_add_finrank_ker g
        have hrg_eq : LinearMap.range g = (LinearMap.ker Bt.toBlocks₂₁.mulVecLin).map π := by
          ext y; simp [g, Submodule.mem_map]
        have hker_pos : 1 ≤ finrank ℂ (LinearMap.ker g) := by
          have hv_mem : (⟨v₀, hv₀_ker⟩ : LinearMap.ker Bt.toBlocks₂₁.mulVecLin) ∈ LinearMap.ker g := by
            show π v₀ = 0
            rw [← LinearMap.mem_ker, hπ_ker]
            exact Submodule.subset_span rfl
          have hne : (⟨v₀, hv₀_ker⟩ : LinearMap.ker Bt.toBlocks₂₁.mulVecLin) ≠ 0 :=
            fun h => hv₀_ne (congrArg Subtype.val h)
          have hle : Submodule.span ℂ {(⟨v₀, hv₀_ker⟩ : LinearMap.ker Bt.toBlocks₂₁.mulVecLin)} ≤
              LinearMap.ker g := by
            rw [Submodule.span_singleton_le_iff_mem]; exact hv_mem
          calc 1 = finrank ℂ (Submodule.span ℂ
                {(⟨v₀, hv₀_ker⟩ : LinearMap.ker Bt.toBlocks₂₁.mulVecLin)}) :=
              (finrank_span_singleton hne).symm
            _ ≤ finrank ℂ (LinearMap.ker g) := Submodule.finrank_mono hle
        rw [hrg_eq] at hnull
        omega
      have hMQ_rk : (Mπ * Bt.toBlocks₁₂).rank ≤ 1 := by
        rw [← finrank_range_mulVecLin]
        exact (Submodule.finrank_mono hMQ_rg).trans hmap_dim
      have hsub_rk : ((Mπ * Bt.toBlocks₁₂).submatrix r2 c2).rank ≤ 1 :=
        (rank_submatrix_le_of_finite_width _ _ _).trans hMQ_rk
      have hdet0 : ((Mπ * Bt.toBlocks₁₂).submatrix r2 c2).det = 0 := by
        by_contra hne
        have e := rank_of_det_ne_zero hne
        rw [Fintype.card_fin] at e
        omega
      have hev : Q2poly.det.eval t = ((Mπ * Bt.toBlocks₁₂).submatrix r2 c2).det := by
        have hlin : (Mπ * Bt.toBlocks₁₂).submatrix r2 c2 = QBs + t • QB₀s := by
          have h1 : Bt.toBlocks₁₂ = B.toBlocks₁₂ + t • B₀.toBlocks₁₂ := rfl
          rw [h1, Matrix.mul_add, Matrix.mul_smul]
          rfl
        rw [hlin]
        exact eval_det_add_X_smul QBs QB₀s t
      rw [hev, hdet0]
    have h0 : Q2poly.det.eval 0 = QBs.det := by
      dsimp only [Q2poly]
      rw [eval_det_add_X_smul, zero_smul, add_zero]
    rw [hQ2_zero, Polynomial.eval_zero] at h0
    exact hdet2 h0.symm
  let I_J : Matrix (Fin (Fintype.card J - 4)) (Fin (Fintype.card J - 4)) ℂ := 1
  let Qproj := mulSpace Mπ (QSpace L') I_J
  have hQproj_max : maxRank Qproj ≤ 1 := by
    rw [maxRank_le_iff]
    rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    change (Mπ * B.toBlocks₁₂ * I_J).rank ≤ 1
    rw [show I_J = 1 from rfl, Matrix.mul_one]
    exact hMQ_le1 B hB
  have hQproj_cr : compressionRank Qproj ≤ 1 := by
    rcases Nat.eq_zero_or_pos (maxRank Qproj) with h0 | hpos
    · have : compressionRank Qproj = 0 := by
        rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact h0
      omega
    · have h1 : maxRank Qproj = 1 := by omega
      rw [compressionRank_eq_one_of_maxRank_eq_one Qproj h1]
  obtain ⟨U, hU⟩ := exists_compressionRank_eq Qproj
  have him_le : (imageSubspace (QSpace L') U).map π ≤ imageSubspace Qproj U := by
    rw [Submodule.map_le_iff_le_comap, imageSubspace_le_iff]
    intro Qm hQm u hu
    change π (Qm *ᵥ u) ∈ imageSubspace Qproj U
    have heq : π (Qm *ᵥ u) = (Mπ * Qm * I_J) *ᵥ u := by
      rw [← hMπ_apply, show I_J = 1 from rfl, Matrix.mul_one, mulVec_mulVec]
    rw [heq]
    exact mulVec_mem_imageSubspace (Submodule.mem_map.mpr ⟨Qm, hQm, rfl⟩) hu
  have hdim_V : finrank ℂ (imageSubspace (QSpace L') U) ≤
      finrank ℂ (imageSubspace Qproj U) + 1 := by
    let g := π.domRestrict (imageSubspace (QSpace L') U)
    have hnull := LinearMap.finrank_range_add_finrank_ker g
    have hrg : LinearMap.range g = (imageSubspace (QSpace L') U).map π := by
      ext y; simp [g, Submodule.mem_map]
    have hker_le : finrank ℂ (LinearMap.ker g) ≤ 1 := by
      let emb := (imageSubspace (QSpace L') U).subtype.domRestrict (LinearMap.ker g)
      have hemb_inj : Function.Injective emb := fun x y h => Subtype.ext (Subtype.val_injective h)
      have hemb_le : LinearMap.range emb ≤ Submodule.span ℂ {v₀} := by
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        rw [← hπ_ker]
        exact hx
      rw [← LinearMap.finrank_range_of_inj hemb_inj]
      exact (Submodule.finrank_mono hemb_le).trans (by rw [finrank_span_singleton hv₀_ne])
    have hrg_le := Submodule.finrank_mono him_le
    rw [hrg] at hnull
    omega
  have hcost : compressionCost (QSpace L') U ≤ compressionCost Qproj U + 1 := by
    unfold compressionCost; omega
  have hcrQ_le2 : compressionRank (QSpace L') ≤ 2 :=
    (compressionRank_le _ U).trans (hcost.trans (by rw [hU]; omega))
  omega

/-- Second unit of loss: `n(L) <= 2 c(L) - 2` for every matrix space with `c(L) >= 3`. -/
theorem compressionRank_le_two_mul_maxRank_sub_two :
    ∀ (r : ℕ), 3 ≤ r → ∀ {I J : Type} [Fintype I] [Fintype J]
      (L : Submodule ℂ (Matrix I J ℂ)), maxRank L = r → compressionRank L ≤ 2 * r - 2 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr3 I J _ _ L hL
    by_cases hr4 : r = 4
    · subst hr4
      exact rank_four_compression_le_six L hL
    obtain ⟨A₀, hA₀, hA₀r⟩ := exists_rank_eq_maxRank L
    obtain ⟨L', hpiv, hmax', hcr', _⟩ := exists_pivot_transform L hA₀ r (hA₀r.trans hL)
    have hmax_le : maxRank L' ≤ r := by rw [hmax', hL]
    have hsum := maxRank_Q_add_R_le hpiv hmax_le
    have hQ := compressionRank_le_add_Q hpiv hmax_le
    have hR := compressionRank_le_add_R hpiv hmax_le
    rw [hcr'] at hQ hR
    have step : ∀ {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂]
        (M : Submodule ℂ (Matrix K₁ K₂ ℂ)),
        2 * maxRank M ≤ r → compressionRank L ≤ r + compressionRank M →
        compressionRank L ≤ 2 * r - 2 := by
      intro K₁ K₂ _ _ M hu hcrM
      set u := maxRank M
      by_cases hu3 : 3 ≤ u
      · have hM := ih u (by omega) hu3 M rfl
        omega
      · by_cases hu0 : u = 0
        · have hc0 : compressionRank M = 0 := by
            rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact hu0
          omega
        · have hM := compressionRank_le_two_mul_maxRank_sub_one u (by omega) M rfl
          omega
    by_cases hle : maxRank (QSpace L') ≤ maxRank (RSpace L')
    · exact step (QSpace L') (by omega) hQ
    · exact step (RSpace L') (by omega) hR

end SecondUnitOfLoss

section SubmodularReduction
variable {I J : Type} [Fintype I] [Fintype J]

private theorem exists_col_drop {L : Submodule ℂ (Matrix I J ℂ)}
    (hlt : compressionRank L < Fintype.card J) :
    ∃ j₀ : J, compressionRank (submatrixSpace L id (fun j : {j : J // j ≠ j₀} => j.val)) =
      compressionRank L := by
  set l := compressionRank L
  have hcost_ge (U : Submodule ℂ (J → ℂ)) : l ≤ compressionCost L U := compressionRank_le L U
  have hmin_inf : ∀ U W : Submodule ℂ (J → ℂ),
      compressionCost L U = l → compressionCost L W = l →
      compressionCost L (U ⊓ W) = l := by
    intro U W hU hW
    have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq U W
    have him_sup := imageSubspace_sup L U W
    have him_inf := imageSubspace_inf_le L U W
    have him_dim := Submodule.finrank_sup_add_finrank_inf_eq (imageSubspace L U) (imageSubspace L W)
    have hinf_le := Submodule.finrank_mono him_inf
    have hUle : finrank ℂ U ≤ Fintype.card J := by simpa [Module.finrank_pi] using Submodule.finrank_le U
    have hWle : finrank ℂ W ≤ Fintype.card J := by simpa [Module.finrank_pi] using Submodule.finrank_le W
    have hSule : finrank ℂ (U ⊔ W : Submodule ℂ (J → ℂ)) ≤ Fintype.card J := by
      simpa [Module.finrank_pi] using Submodule.finrank_le (U ⊔ W)
    have hInle : finrank ℂ (U ⊓ W : Submodule ℂ (J → ℂ)) ≤ Fintype.card J := by
      simpa [Module.finrank_pi] using Submodule.finrank_le (U ⊓ W)
    have hcost_sup := hcost_ge (U ⊔ W)
    have hcost_inf := hcost_ge (U ⊓ W)
    unfold compressionCost at hU hW hcost_sup hcost_inf ⊢
    rw [him_sup] at hcost_sup
    omega
  let P (d : ℕ) := ∃ U : Submodule ℂ (J → ℂ), compressionCost L U = l ∧ finrank ℂ U = d
  have hPex : ∃ d, P d := by
    obtain ⟨U, hU⟩ := exists_compressionRank_eq L
    exact ⟨finrank ℂ U, U, hU, rfl⟩
  let d₀ := Nat.find hPex
  obtain ⟨U₀, hU₀_cost, hU₀_dim⟩ := Nat.find_spec hPex
  have hU₀_min : ∀ U : Submodule ℂ (J → ℂ), compressionCost L U = l → U₀ ≤ U := by
    intro U hU
    have hinf_cost : compressionCost L (U₀ ⊓ U) = l := hmin_inf U₀ U hU₀_cost hU
    have hle : d₀ ≤ finrank ℂ (U₀ ⊓ U : Submodule ℂ (J → ℂ)) :=
      Nat.find_min' hPex ⟨U₀ ⊓ U, hinf_cost, rfl⟩
    have heq : U₀ ⊓ U = U₀ :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    exact inf_eq_left.mp heq
  have hU₀_pos : 0 < finrank ℂ U₀ := by
    unfold compressionCost at hU₀_cost
    omega
  have hU₀_ne : U₀ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU₀_pos; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU₀_ne
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, v j₀ ≠ 0 := by
    by_contra! h; exact hv_ne (funext h)
  refine ⟨j₀, le_antisymm (compressionRank_submatrixSpace_le _ _ _) ?_⟩
  let Lsub := submatrixSpace L id (fun j : {j : J // j ≠ j₀} => j.val)
  obtain ⟨Us, hUs⟩ := exists_compressionRank_eq Lsub
  rw [← hUs]
  let emb : ({j : J // j ≠ j₀} → ℂ) →ₗ[ℂ] (J → ℂ) := {
    toFun := fun x j => if h : j ≠ j₀ then x ⟨j, h⟩ else 0
    map_add' := fun x y => by ext j; by_cases h : j = j₀ <;> simp [h]
    map_smul' := fun c x => by ext j; by_cases h : j = j₀ <;> simp [h]
  }
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    ext ⟨j, hj⟩
    have := congrFun hxy j
    simpa [emb, hj] using this
  let U : Submodule ℂ (J → ℂ) := Us.map emb
  have hU_dim : finrank ℂ U = finrank ℂ Us := finrank_map_inj hemb_inj Us
  have hv_not : v ∉ U := by
    rintro ⟨x, _, hx⟩
    have := congrFun hx j₀
    simp [emb] at this
    exact hj₀ this.symm
  have hU_not_min : compressionCost L U ≠ l := fun h => hv_not (hU₀_min U h hv_mem)
  have hU_gt : l < compressionCost L U := lt_of_le_of_ne (hcost_ge U) hU_not_min.symm
  have him_eq : imageSubspace L U ≤ imageSubspace Lsub Us := by
    rw [imageSubspace_le_iff]
    rintro A hA _ ⟨x, hx, rfl⟩
    have heq : A *ᵥ emb x = (A.submatrix id (fun j : {j : J // j ≠ j₀} => j.val)) *ᵥ x := by
      ext i
      simp only [mulVec, dotProduct, emb, LinearMap.coe_mk, AddHom.coe_mk, submatrix_apply, id_eq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte, mul_zero, zero_add]
      refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
    have hAsub : A.submatrix id (fun j : {j : J // j ≠ j₀} => j.val) ∈ Lsub := ⟨A, hA, rfl⟩
    rw [heq]
    exact mulVec_mem_imageSubspace hAsub hx
  have him_dim := Submodule.finrank_mono him_eq
  have hcard : Fintype.card {j : J // j ≠ j₀} + 1 = Fintype.card J := card_ne_add_one j₀
  have hUs_le : finrank ℂ Us ≤ Fintype.card {j : J // j ≠ j₀} := by
    simpa [Module.finrank_pi] using Submodule.finrank_le Us
  unfold compressionCost at hU_gt ⊢
  omega

private theorem exists_col_submatrix_compressionRank :
    ∀ (k : ℕ) {I J : Type} [Fintype I] [Fintype J] (L : Submodule ℂ (Matrix I J ℂ)),
      Fintype.card J - compressionRank L = k →
      ∃ t : Finset J, t.card = compressionRank L ∧
        compressionRank (submatrixSpace L id (fun j : t => j.val)) = compressionRank L := by
  intro k
  induction k with
  | zero =>
    intro I J _ _ L hk
    have hle := compressionRank_le_card_cols L
    have heq : Fintype.card J = compressionRank L := by omega
    refine ⟨Finset.univ, by simp [heq], ?_⟩
    let e : (Finset.univ : Finset J) ≃ J := {
      toFun := fun j => j.val
      invFun := fun j => ⟨j, Finset.mem_univ j⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
    }
    exact compressionRank_submatrixSpace_equiv L (Equiv.refl I) e
  | succ k ih =>
    intro I J _ _ L hk
    have hlt : compressionRank L < Fintype.card J := by omega
    obtain ⟨j₀, hj₀⟩ := exists_col_drop hlt
    let L₁ := submatrixSpace L id (fun j : {j : J // j ≠ j₀} => j.val)
    have hcard : Fintype.card {j : J // j ≠ j₀} + 1 = Fintype.card J := card_ne_add_one j₀
    obtain ⟨t₁, ht₁_card, ht₁_cr⟩ := ih L₁ (by rw [show compressionRank L₁ = compressionRank L from hj₀]; omega)
    let t : Finset J := t₁.map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨t, by rw [Finset.card_map, ht₁_card, hj₀], ?_⟩
    have hcr_eq : compressionRank (submatrixSpace L id (fun j : t => j.val)) =
        compressionRank (submatrixSpace L₁ id (fun j : t₁ => j.val)) := by
      let f : t₁ → t := fun x => ⟨x.val.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
      have hf_bij : Function.Bijective f := by
        constructor
        · intro x y hxy
          exact Subtype.ext (Subtype.ext (congrArg (fun z : t => z.val) hxy))
        · intro ⟨y, hy⟩
          obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
          exact ⟨⟨z, hz⟩, rfl⟩
      let e : t₁ ≃ t := Equiv.ofBijective f hf_bij
      have hcomp : submatrixSpace L₁ id (fun j : t₁ => j.val) =
          submatrixSpace (submatrixSpace L id (fun j : t => j.val)) (Equiv.refl I) e := by
        rw [submatrixSpace_comp, submatrixSpace_comp]
        rfl
      rw [hcomp, compressionRank_submatrixSpace_equiv]
    rw [hcr_eq, ht₁_cr, hj₀]

/-- Submodular coordinate reduction: every matrix space of compression rank `l`
has an `l x l` coordinate submatrix of compression rank `l`. -/
theorem exists_square_submatrix_compressionRank (L : Submodule ℂ (Matrix I J ℂ)) :
    ∃ (s : Finset I) (t : Finset J),
      s.card = compressionRank L ∧ t.card = compressionRank L ∧
      compressionRank (submatrixSpace L (fun i : s => i.val) (fun j : t => j.val)) =
        compressionRank L := by
  obtain ⟨t, ht_card, ht_cr⟩ := exists_col_submatrix_compressionRank
    (Fintype.card J - compressionRank L) L rfl
  let L₁ := submatrixSpace L id (fun j : t => j.val)
  have htr_cr : compressionRank (transposeSpace L₁) = compressionRank L := by
    rw [compressionRank_transpose, ht_cr]
  obtain ⟨s, hs_card, hs_cr⟩ := exists_col_submatrix_compressionRank
    (Fintype.card I - compressionRank (transposeSpace L₁)) (transposeSpace L₁) rfl
  refine ⟨s, t, by rw [hs_card, htr_cr], ht_card, ?_⟩
  have htr_sub : submatrixSpace (transposeSpace L₁) id (fun i : s => i.val) =
      transposeSpace (submatrixSpace L (fun i : s => i.val) (fun j : t => j.val)) := by
    ext B
    simp only [submatrixSpace, transposeSpace, Submodule.mem_map, L₁]
    constructor
    · rintro ⟨_, ⟨_, ⟨A, hA, rfl⟩, rfl⟩, rfl⟩
      exact ⟨A.submatrix (fun i : s => i.val) (fun j : t => j.val), ⟨A, hA, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨(A.submatrix id (fun j : t => j.val))ᵀ, ⟨A.submatrix id (fun j : t => j.val),
        ⟨A, hA, rfl⟩, rfl⟩, rfl⟩
  rw [← compressionRank_transpose, ← htr_sub, hs_cr, htr_cr]

/-- Principal submatrix coordinate reduction for square spaces:
a principal submatrix of size at most `2 * n(L)` preserves compression rank. -/
theorem exists_principal_submatrix_compressionRank (L : Submodule ℂ (Matrix I I ℂ)) :
    ∃ K : Finset I, K.card ≤ 2 * compressionRank L ∧
      compressionRank (submatrixSpace L (fun i : K => i.val) (fun j : K => j.val)) =
        compressionRank L := by
  obtain ⟨s, t, hs, ht, hst⟩ := exists_square_submatrix_compressionRank L
  let K := s ∪ t
  refine ⟨K, (Finset.card_union_le s t).trans (by omega), le_antisymm
    (compressionRank_submatrixSpace_le _ _ _) ?_⟩
  have hsK : ∀ i : s, i.val ∈ K := fun i => Finset.mem_union_left t i.property
  have htK : ∀ j : t, j.val ∈ K := fun j => Finset.mem_union_right s j.property
  have hfac : submatrixSpace L (fun i : s => i.val) (fun j : t => j.val) =
      submatrixSpace (submatrixSpace L (fun i : K => i.val) (fun j : K => j.val))
        (fun i : s => ⟨i.val, hsK i⟩) (fun j : t => ⟨j.val, htK j⟩) := by
    rw [submatrixSpace_comp]
    rfl
  rw [← hst, hfac]
  exact compressionRank_submatrixSpace_le _ _ _

end SubmodularReduction

section ThreeSetSkewAndNa

/-- A matrix on `I` with bank partition `bank : I -> Fin 3` is pair-supported if all nonzero
entries lie between two fixed distinct banks. -/
def PairSupported {I : Type} (bank : I → Fin 3) (A : Matrix I I ℂ) : Prop :=
  ∃ b₁ b₂ : Fin 3, b₁ ≠ b₂ ∧
    ∀ i j : I, A i j ≠ 0 → (bank i = b₁ ∧ bank j = b₂) ∨ (bank i = b₂ ∧ bank j = b₁)

/-- Complex skew matrix space of the three-set kind with ordinary rank at most `2 * a`. -/
def ThreeSetSkew (a : ℕ) {I : Type} [Fintype I] (bank : I → Fin 3)
    (L : Submodule ℂ (Matrix I I ℂ)) : Prop :=
  (∀ A ∈ L, Aᵀ = -A) ∧ maxRank L ≤ 2 * a ∧
    ∃ G : Set (Matrix I I ℂ), (∀ A ∈ G, PairSupported bank A) ∧ Submodule.span ℂ G = L

theorem threeSetSkew_principal {a : ℕ} {I : Type} [Fintype I] {bank : I → Fin 3}
    {L : Submodule ℂ (Matrix I I ℂ)} (hL : ThreeSetSkew a bank L) (K : Finset I) :
    ThreeSetSkew a (fun i : K => bank i.val)
      (submatrixSpace L (fun i : K => i.val) (fun j : K => j.val)) := by
  obtain ⟨hskew, hmax, G, hGp, hGspan⟩ := hL
  refine ⟨?_, (maxRank_submatrixSpace_le _ _ _).trans hmax, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    ext i j
    exact congrArg (fun M : Matrix I I ℂ => M i.val j.val) (hskew A hA)
  · refine ⟨submatrixLM (fun i : K => i.val) (fun j : K => j.val) '' G, ?_, ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨b₁, b₂, hne, hsup⟩ := hGp A hA
      exact ⟨b₁, b₂, hne, fun i j hij => hsup i.val j.val hij⟩
    · rw [← Submodule.map_span, hGspan]
      rfl

theorem threeSetSkew_equiv {a : ℕ} {I I' : Type} [Fintype I] [Fintype I']
    {bank : I → Fin 3} {L : Submodule ℂ (Matrix I I ℂ)} (hL : ThreeSetSkew a bank L)
    (e : I' ≃ I) :
    ThreeSetSkew a (bank ∘ e) (submatrixSpace L e e) := by
  obtain ⟨hskew, hmax, G, hGp, hGspan⟩ := hL
  refine ⟨?_, (maxRank_submatrixSpace_le _ _ _).trans hmax, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    ext i j
    exact congrArg (fun M : Matrix I I ℂ => M (e i) (e j)) (hskew A hA)
  · refine ⟨submatrixLM e e '' G, ?_, ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨b₁, b₂, hne, hsup⟩ := hGp A hA
      exact ⟨b₁, b₂, hne, fun i j hij => hsup (e i) (e j) hij⟩
    · rw [← Submodule.map_span, hGspan]
      rfl

/-- `l` is achievable as the compression rank of a three-set skew space of max rank `<= 2a`. -/
def AchievableNa (a l : ℕ) : Prop :=
  ∃ (n : ℕ) (bank : Fin n → Fin 3) (L : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)),
    ThreeSetSkew a bank L ∧ compressionRank L = l

theorem achievableNa_of_threeSetSkew {a : ℕ} {I : Type} [Fintype I] {bank : I → Fin 3}
    {L : Submodule ℂ (Matrix I I ℂ)} (hL : ThreeSetSkew a bank L) :
    AchievableNa a (compressionRank L) := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  exact ⟨Fintype.card I, bank ∘ e, submatrixSpace L e e,
    threeSetSkew_equiv hL e, compressionRank_submatrixSpace_equiv L e e⟩

theorem achievableNa_zero (a : ℕ) : AchievableNa a 0 := by
  refine ⟨0, Fin.elim0, ⊥, ⟨?_, ?_, ∅, by simp, by simp⟩, (compressionRank_eq_zero_iff _).mpr rfl⟩
  · intro A hA; rw [(Submodule.mem_bot ℂ).mp hA]; simp
  · rw [show maxRank (⊥ : Submodule ℂ (Matrix (Fin 0) (Fin 0) ℂ)) = 0 from
      (maxRank_eq_zero_iff _).mpr rfl]
    exact Nat.zero_le _

theorem achievableNa_le_four_mul_sub_one {a l : ℕ} (ha : 1 ≤ a) (h : AchievableNa a l) :
    l ≤ 4 * a - 1 := by
  obtain ⟨n, bank, L, ⟨_, hmax, _⟩, rfl⟩ := h
  rcases Nat.eq_zero_or_pos (maxRank L) with h0 | hpos
  · have : compressionRank L = 0 := by
      rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact h0
    omega
  · have hle := compressionRank_le_two_mul_maxRank_sub_one (maxRank L) hpos L rfl
    omega

theorem achievableNa_le_four_mul_sub_two {a l : ℕ} (ha : 2 ≤ a) (h : AchievableNa a l) :
    l ≤ 4 * a - 2 := by
  obtain ⟨n, bank, L, ⟨_, hmax, _⟩, rfl⟩ := h
  by_cases h3 : 3 ≤ maxRank L
  · have hle := compressionRank_le_two_mul_maxRank_sub_two (maxRank L) h3 L rfl
    omega
  · have hle := compressionRank_le_two_mul_maxRank L
    omega

theorem achievableNa_le_four_mul {a l : ℕ} (h : AchievableNa a l) : l ≤ 4 * a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨n, bank, L, ⟨_, hmax, _⟩, rfl⟩ := h
    have h0 : maxRank L = 0 := Nat.eq_zero_of_le_zero hmax
    have : compressionRank L = 0 := by
      rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact h0
    omega
  · exact (achievableNa_le_four_mul_sub_one ha h).trans (by omega)

/-- Coordinate cap equivalence: `8a - 2` coordinates suffice for `a >= 1`. -/
theorem achievableNa_coord_cap {a l : ℕ} (ha : 1 ≤ a) :
    AchievableNa a l ↔
      ∃ n ≤ 8 * a - 2, ∃ (bank : Fin n → Fin 3) (L : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)),
        ThreeSetSkew a bank L ∧ compressionRank L = l := by
  constructor
  · intro h
    have hl_le : l ≤ 4 * a - 1 := achievableNa_le_four_mul_sub_one ha h
    obtain ⟨n, bank, L, hL, rfl⟩ := h
    obtain ⟨K, hK_card, hK_cr⟩ := exists_principal_submatrix_compressionRank L
    let e : Fin K.card ≃ K := Fintype.equivOfCardEq (by simp)
    let L_K := submatrixSpace L (fun i : K => i.val) (fun j : K => j.val)
    have hLK_skew := threeSetSkew_principal hL K
    refine ⟨K.card, by omega, (fun i : K => bank i.val) ∘ e, submatrixSpace L_K e e,
      threeSetSkew_equiv hLK_skew e, ?_⟩
    rw [compressionRank_submatrixSpace_equiv, hK_cr]
  · rintro ⟨n, _, bank, L, hL, hcr⟩
    exact ⟨n, bank, L, hL, hcr⟩

/-- Optimal compression rank `N_a` of a three-set skew space of max ordinary rank `<= 2a`. -/
def Na (a : ℕ) : ℕ :=
  Nat.findGreatest (AchievableNa a) (4 * a)

theorem Na_spec (a : ℕ) : AchievableNa a (Na a) :=
  Nat.findGreatest_spec (P := AchievableNa a) (Nat.zero_le _) (achievableNa_zero a)

theorem le_Na_of_achievable {a l : ℕ} (h : AchievableNa a l) : l ≤ Na a :=
  Nat.le_findGreatest (achievableNa_le_four_mul h) h

theorem compressionRank_le_Na {a : ℕ} {I : Type} [Fintype I] {bank : I → Fin 3}
    {L : Submodule ℂ (Matrix I I ℂ)} (hL : ThreeSetSkew a bank L) :
    compressionRank L ≤ Na a :=
  le_Na_of_achievable (achievableNa_of_threeSetSkew hL)

theorem Na_zero : Na 0 = 0 := by
  have h := achievableNa_le_four_mul (Na_spec 0)
  omega

theorem Na_le_four_mul_sub_one {a : ℕ} (ha : 1 ≤ a) : Na a ≤ 4 * a - 1 :=
  achievableNa_le_four_mul_sub_one ha (Na_spec a)

theorem Na_le_four_mul_sub_two {a : ℕ} (ha : 2 ≤ a) : Na a ≤ 4 * a - 2 :=
  achievableNa_le_four_mul_sub_two ha (Na_spec a)

/-- Explicit elementary skew generator for a single edge `(u, v)` of a triangle in block `k`. -/
private def triangleGen (a : ℕ) (idx : Fin a × Fin 3) :
    Matrix (Fin a × Fin 3) (Fin a × Fin 3) ℂ :=
  let k := idx.1
  let b := idx.2
  let b₁ : Fin 3 := if b = 0 then 1 else if b = 1 then 2 else 0
  let b₂ : Fin 3 := if b = 0 then 2 else if b = 1 then 0 else 1
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  Matrix.of fun p q =>
    if p = (k, b₁) ∧ q = (k, b₂) then c
    else if p = (k, b₂) ∧ q = (k, b₁) then -c
    else 0

private theorem triangleGen_skew (a : ℕ) (idx : Fin a × Fin 3) :
    (triangleGen a idx)ᵀ = -triangleGen a idx := by
  ext ⟨k₁, c₁⟩ ⟨k₂, c₂⟩
  rcases idx with ⟨k, b⟩
  fin_cases b <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [triangleGen] <;> by_cases hk : k₁ = k <;> by_cases hk2 : k₂ = k <;> simp [hk, hk2]

private theorem triangleGen_pairSupported (a : ℕ) (idx : Fin a × Fin 3) :
    PairSupported (fun p : Fin a × Fin 3 => p.2) (triangleGen a idx) := by
  rcases idx with ⟨k, b⟩
  fin_cases b
  · refine ⟨1, 2, by decide, ?_⟩
    rintro ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ hne
    fin_cases c₁ <;> fin_cases c₂ <;> simp [triangleGen] at hne ⊢
  · refine ⟨2, 0, by decide, ?_⟩
    rintro ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ hne
    fin_cases c₁ <;> fin_cases c₂ <;> simp [triangleGen] at hne ⊢
  · refine ⟨0, 1, by decide, ?_⟩
    rintro ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ hne
    fin_cases c₁ <;> fin_cases c₂ <;> simp [triangleGen] at hne ⊢

private theorem triangleGen_gram (a : ℕ) :
    ∑ idx : Fin a × Fin 3, triangleGen a idx * (triangleGen a idx)ᴴ =
      (1 : Matrix (Fin a × Fin 3) (Fin a × Fin 3) ℂ) := by
  have hc2_mul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← pow_two, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ext ⟨k₁, c₁⟩ ⟨k₂, c₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Finset.sum_eq_single k₁]
    · fin_cases c₁ <;> fin_cases c₂ <;>
        simp [triangleGen, Fin.sum_univ_three, hc2_mul] <;> norm_num
    · intro k _ hne
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro k' _
      apply Finset.sum_eq_zero
      intro c' _
      fin_cases b <;> simp [triangleGen, hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [Prod.mk.injEq, hk, false_and, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro k' _
    apply Finset.sum_eq_zero
    intro c' _
    by_cases h1 : k₁ = k
    · subst h1
      have h2 : k₂ ≠ k₁ := Ne.symm hk
      fin_cases b <;> simp [triangleGen, h2]
    · fin_cases b <;> simp [triangleGen, h1]

private theorem triangleSpan_block_zero (a : ℕ) {A : Matrix (Fin a × Fin 3) (Fin a × Fin 3) ℂ}
    (hA : A ∈ spanSpace (triangleGen a)) :
    ∀ k₁ k₂ c₁ c₂, k₁ ≠ k₂ → A (k₁, c₁) (k₂, c₂) = 0 := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨k, b⟩, rfl⟩ := hx
    intro k₁ k₂ c₁ c₂ hne
    fin_cases b <;> simp only [triangleGen, Matrix.of_apply, Prod.mk.injEq] <;>
      split_ifs <;> first | rfl | (exfalso; apply hne; omega)
  | zero => intro _ _ _ _ _; rfl
  | add x y _ _ hx hy =>
    intro k₁ k₂ c₁ c₂ hne
    simp [hx k₁ k₂ c₁ c₂ hne, hy k₁ k₂ c₁ c₂ hne]
  | smul c x _ hx =>
    intro k₁ k₂ c₁ c₂ hne
    simp [hx k₁ k₂ c₁ c₂ hne]

private theorem triangleSpan_rank_le (a : ℕ) {A : Matrix (Fin a × Fin 3) (Fin a × Fin 3) ℂ}
    (hA : A ∈ spanSpace (triangleGen a)) :
    A.rank ≤ 2 * a := by
  have hskew : Aᵀ = -A := by
    induction hA using Submodule.span_induction with
    | mem x hx => obtain ⟨idx, rfl⟩ := hx; exact triangleGen_skew a idx
    | zero => simp
    | add x y _ _ hx hy => rw [transpose_add, hx, hy, neg_add]
    | smul c x _ hx => rw [transpose_smul, hx, smul_neg]
  have hblock := triangleSpan_block_zero a hA
  let blk (k : Fin a) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun c₁ c₂ => A (k, c₁) (k, c₂)
  have hblk_rk (k : Fin a) : (blk k).rank ≤ 2 := by
    have hsk : (blk k)ᵀ = -blk k := by
      ext c₁ c₂; exact congrArg (fun M : Matrix _ _ ℂ => M (k, c₁) (k, c₂)) hskew
    have hdet0 : (blk k).det = 0 := by
      have h := det_transpose (blk k)
      rw [hsk, det_neg, Fintype.card_fin] at h
      have hneg : (-1 : ℂ) ^ 3 = -1 := by norm_num
      rw [hneg, neg_one_mul] at h
      linear_combination -h / 2
    by_contra! hgt
    have hle := (blk k).rank_le_card_width
    rw [Fintype.card_fin] at hle
    have heq : (blk k).rank = Fintype.card (Fin 3) := by rw [Fintype.card_fin]; omega
    have hu := (blk k).isUnit_iff_isUnit_det.mp
      (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr heq))
    exact (isUnit_iff_ne_zero.mp hu) hdet0
  let emb (k : Fin a) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin a × Fin 3 → ℂ) := {
    toFun := fun v p => if p.1 = k then v p.2 else 0
    map_add' := fun u v => by ext ⟨k', c⟩; by_cases h : k' = k <;> simp [h]
    map_smul' := fun c v => by ext ⟨k', c'⟩; by_cases h : k' = k <;> simp [h]
  }
  let sub (k : Fin a) : Submodule ℂ (Fin a × Fin 3 → ℂ) := (blk k).mulVecLin.range.map (emb k)
  have hrg : A.mulVecLin.range ≤ Finset.univ.sup sub := by
    rintro _ ⟨x, rfl⟩
    have hdecomp : A *ᵥ x = ∑ k : Fin a, emb k (blk k *ᵥ (fun c => x (k, c))) := by
      ext ⟨k', c'⟩
      rw [Finset.sum_apply, Finset.sum_eq_single k']
      · simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, mulVec, dotProduct,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single k']
        · rfl
        · intro k _ hne
          apply Finset.sum_eq_zero; intro c _; rw [hblock k' k c' c hne.symm, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k _ hne; simp [emb, hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [mulVecLin_apply, hdecomp]
    exact Submodule.sum_mem _ fun k _ =>
      Finset.le_sup (f := sub) (Finset.mem_univ k) ⟨blk k *ᵥ (fun c => x (k, c)), ⟨_, rfl⟩, rfl⟩
  have hfin := Submodule.finrank_mono hrg
  rw [finrank_range_mulVecLin] at hfin
  have hsup_le : ∀ s : Finset (Fin a),
      finrank ℂ (s.sup sub : Submodule ℂ (Fin a × Fin 3 → ℂ)) ≤ s.card * 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem hks, add_mul, one_mul]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (sub k) (s.sup sub)
      have hk_le : finrank ℂ (sub k) ≤ 2 :=
        (Submodule.finrank_map_le _ _).trans (by rw [finrank_range_mulVecLin]; exact hblk_rk k)
      omega
  have hle := hfin.trans (hsup_le Finset.univ)
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Triangle direct-sum lower bound: `3 * a <= N_a`. -/
theorem three_mul_le_Na (a : ℕ) : 3 * a ≤ Na a := by
  let L := spanSpace (triangleGen a)
  have hskew_all : ∀ A ∈ L, Aᵀ = -A := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem x hx => obtain ⟨idx, rfl⟩ := hx; exact triangleGen_skew a idx
    | zero => simp
    | add x y _ _ hx hy => rw [transpose_add, hx, hy, neg_add]
    | smul c x _ hx => rw [transpose_smul, hx, smul_neg]
  have h3set : ThreeSetSkew a (fun p : Fin a × Fin 3 => p.2) L := by
    refine ⟨hskew_all, maxRank_le_iff.mpr fun A hA => triangleSpan_rank_le a hA,
      Set.range (triangleGen a), ?_, rfl⟩
    rintro _ ⟨idx, rfl⟩
    exact triangleGen_pairSupported a idx
  have hgram := triangleGen_gram a
  have hl : ∑ idx : Fin a × Fin 3, triangleGen a idx * (triangleGen a idx)ᴴ ≤
      ((1 : ℝ) : ℂ) • (1 : Matrix (Fin a × Fin 3) (Fin a × Fin 3) ℂ) := by
    rw [hgram, Complex.ofReal_one, one_smul]
  have hr : ∑ idx : Fin a × Fin 3, (triangleGen a idx)ᴴ * triangleGen a idx ≤
      ((1 : ℝ) : ℂ) • (1 : Matrix (Fin a × Fin 3) (Fin a × Fin 3) ℂ) :=
    skew_dual_cap (triangleGen a) 1 (triangleGen_skew a) hl
  have htr := gram_trace_le_compressionRank (triangleGen a) 1 hl hr
  rw [hgram, trace_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Complex.natCast_re, one_mul] at htr
  have h3a : 3 * a ≤ compressionRank L := by
    have : (a * 3 : ℕ) ≤ compressionRank L := by exact_mod_cast htr
    omega
  exact h3a.trans (compressionRank_le_Na h3set)

/-- Exact value `N_1 = 3`. -/
theorem Na_one : Na 1 = 3 := by
  have hlo := three_mul_le_Na 1
  have hhi := Na_le_four_mul_sub_one (a := 1) le_rfl
  omega

/-- Exact value `N_2 = 6`. -/
theorem Na_two : Na 2 = 6 := by
  have hlo := three_mul_le_Na 2
  have hhi := Na_le_four_mul_sub_two (a := 2) le_rfl
  omega

end ThreeSetSkewAndNa

end SecantEndpoint
