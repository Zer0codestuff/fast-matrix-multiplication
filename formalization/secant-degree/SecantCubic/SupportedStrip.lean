import SecantCubic.JointSupport

/-!
# Horizontal strips from suffix symmetry

A nonzero Fourier coordinate of a suffix-invariant test vector determines
a horizontal strip. We restrict one Fourier row to the skew block of that
coordinate, then apply the converse Pieri rule.
-/
noncomputable section
namespace SecantCubic.SignedModel
open Finset Equiv Matrix YD YoungIdem YoungOrth YoungRep YoungPieri CoxeterPerm
open scoped Classical

variable {N r m : ℕ} {ι : Type} {μ : YDiag N} {ν : YDiag r}

private theorem glue_range (hr : r ≤ N) (hn : ν.1 ≤ μ.1) (T : SYT ν.1)
    (S : SkewSYT ν.1 μ.1) (U : SYT μ.1)
    (hp : ∀ k : Fin μ.1.cells.card, k.val < r → U.pos k = (glue hn T S).pos k) :
    U ∈ Set.range (glue hn T) := by
  obtain ⟨⟨⟨ρ,hρ⟩,A,B⟩,rfl⟩ := (branchEquiv hr μ).symm.surjective U
  change ∀ k : Fin μ.1.cells.card, k.val < r → (glue hρ A B).pos k = _ at hp
  have he (j : ℕ) (hj : j < r) :
      A.pos ⟨j,by rw [ρ.2]; exact hj⟩ = T.pos ⟨j,by rw [ν.2]; exact hj⟩ := by
    have e := hp ⟨j,by rw [μ.2]; omega⟩ hj
    rw [glue_pos_lt _ _ _ _ (by dsimp; rw [ρ.2]; exact hj),
      glue_pos_lt _ _ _ _ (by dsimp; rw [ν.2]; exact hj)] at e
    exact e
  have heq : ρ = ν := by
    apply Subtype.ext
    apply YoungDiagram.ext
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := A.toEquiv.surjective ⟨x,hx⟩
      have ex : A.pos j = x := congrArg Subtype.val hj
      rw [← ex,he j.val (lt_of_lt_of_eq j.isLt ρ.2)]
      exact (T.toEquiv _).property
    · intro hx
      obtain ⟨j,hj⟩ := T.toEquiv.surjective ⟨x,hx⟩
      have ex : T.pos j = x := congrArg Subtype.val hj
      rw [← ex,← he j.val (lt_of_lt_of_eq j.isLt ν.2)]
      exact (A.toEquiv _).property
  subst ρ
  have ha : A = T := by
    apply SYT.ext
    exact Equiv.ext fun j => Subtype.ext (he j.val (lt_of_lt_of_eq j.isLt ν.2))
  subst A
  exact ⟨B,rfl⟩

theorem suffix_block (h : r + m = N) (hn : ν.1 ≤ μ.1) (T : SYT ν.1)
    (S : SkewSYT ν.1 μ.1) (U : SYT μ.1) (hu : U ∉ Set.range (glue hn T))
    (i : ℕ) (hi : i + 1 < m) :
    yMatN μ (embedRight h (adjSwap i hi)) (glue hn T S) U = 0 := by
  rw [embedRight_adjSwap h i hi]
  unfold yMatN adjSwap
  rw [permCongr_swap]
  have hiμ : r + i + 1 < μ.1.cells.card := by rw [μ.2]; omega
  change yMat μ.1 (adjSwap (r+i) hiμ) _ _ = _
  rw [yMat_adjSwap]
  unfold adjMat
  split
  · next he => exact (hu ⟨S,he.symm⟩).elim
  split
  · next he =>
    exfalso
    apply hu
    apply glue_range (by omega) hn T S
    intro k hk
    have hf : adjSwap (r+i) hiμ k = k :=
      swap_apply_of_ne_of_ne (by intro e; rw [e] at hk; dsimp at hk; omega)
        (by intro e; rw [e] at hk; dsimp at hk; omega)
    simp only [SYT.pos,he,Equiv.trans_apply,hf]
  · rfl


theorem coeff_invariant (G : Fibres N ι) (π : Perm (Fin N))
    (hg : ∀ σ, G (σ * π) = G σ) (μ : YDiag N) (A : SYT μ.1) (j : ι) :
    let v := fun U => star (coeff G (⟨μ,A,U⟩,j))
    yMatN μ π *ᵥ v = v := by
  intro v
  let c : ℂ := Real.sqrt ((Fintype.card (SYT μ.1) : ℝ) / (N.factorial : ℝ))
  have ev : v = ∑ σ : Perm (Fin N), (star c * star (G σ j)) •
      (yMatN μ σ⁻¹).col A := by
    funext U
    simp only [v,coeff,Matrix.mulVec,dotProduct,fourierMat,star_sum,star_mul,
      yMatN_inv,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,
      Matrix.conjTranspose_apply,c]
    exact sum_congr rfl fun σ _ => by ring
  rw [ev,mulVec_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ => ?_
  simp only [Equiv.coe_mulRight,hg,mulVec_smul,← Matrix.col_mul_eq_mulVec_col,← yMatN_mul,
    _root_.mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]

theorem invariant_strip (h : r + m = N) (hn : ν.1 ≤ μ.1) (T : SYT ν.1)
    (S : SkewSYT ν.1 μ.1) (v : SYT μ.1 → ℂ) (hv : v (glue hn T S) ≠ 0)
    (hs : ∀ i hi, yMatN μ (embedRight h (adjSwap i hi)) *ᵥ v = v) :
    IsHorizStrip ν.1 μ.1 := by
  let w := fun B => v (glue hn T B)
  refine horizPieri_only_if hn (v := w) (fun hw => hv (congrFun hw S)) ?_
  intro i hi
  have him : i + 1 < m := by
    rw [card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hn),μ.2,ν.2] at hi
    omega
  have inj : Function.Injective (glue hn T) := by
    intro B C e
    have hc := (branchEquiv (by omega : r ≤ N) μ).symm.injective
      (a₁ := ⟨⟨ν,hn⟩,T,B⟩) (a₂ := ⟨⟨ν,hn⟩,T,C⟩) e
    exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hc).2)).2
  funext B
  refine Eq.trans ?_ (congrFun (hs i him) (glue hn T B))
  unfold Matrix.mulVec dotProduct
  refine Fintype.sum_of_injective (glue hn T) inj _ _ ?_ ?_
  · intro U hu
    dsimp only
    rw [suffix_block h hn T B U hu i him,zero_mul]
  · intro C
    dsimp only
    rw [yMatN_embedRight_adjSwap_glue]


/-- Positions removed at a cut of the branching chain. -/
def suffixSet (N r : ℕ) := univ.filter (fun k : Fin N => r ≤ k.val)

/-- Transfer an ordered word to a supported horizontal strip in one color.
The same nonzero coordinate witnesses all the content estimates. -/
theorem word_horizontal_strip [Fintype ι] (h : r + m = N) (R : Fin N → Finset (Fin N))
    (F G : Fibres N ι) (c : Fin N → ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hover : η ≤ ‖pairing (restrictTo (wordEvent (suffixSet N r) R) F) G‖)
    (hg : energy G ≤ 1) (hs : ∀ i hi σ, G (σ * embedRight h (adjSwap i hi)) = G σ)
    (herr : (∑ k : suffixSet N r, let V := testLetter (R k) k F
      4 * energy (starAction k V - (c k : ℂ) • V) + 6 * ((suffixSet N r).card : ℝ)^2 * energy F)
      < δ^2 * η^2) :
    ∃ (μ : YDiag N) (ν : {ν : YDiag r // ν.1 ≤ μ.1}) (A : SYT μ.1) (T : SYT ν.1.1)
      (S : SkewSYT ν.1.1 μ.1) (j : ι),
      let b : MatIdx N × ι := (⟨μ,A,glue ν.2 T S⟩,j)
      IsHorizStrip ν.1.1 μ.1 ∧ coeff (restrictTo (wordEvent (suffixSet N r) R) F) b ≠ 0 ∧
      coeff G b ≠ 0 ∧ (∀ k ∈ suffixSet N r, |boxContent k b.1 - c k| < δ) ∧
      ∀ g : ℤ → ℂ, ∑ k ∈ suffixSet N r, g ((glue ν.2 T S).content (finCongr μ.2.symm k)) =
        ∑ x ∈ μ.1.cells \ ν.1.1.cells, g (cellContent x) := by
  have hr : r ≤ N := by omega
  have hH : ∀ a ∉ suffixSet N r, ∀ k ∈ suffixSet N r, a < k := by
    simp only [suffixSet,mem_filter,mem_univ,true_and,not_le,Fin.lt_def]
    exact fun _ ha _ hk => lt_of_lt_of_le ha hk
  obtain ⟨⟨⟨μ,A,U⟩,j⟩,hx,hy,hb⟩ := word_joint_support _ R hH F G c hδ hη hover hg herr
  obtain ⟨⟨ν,T,S⟩,rfl⟩ := (branchEquiv hr μ).symm.surjective U
  refine ⟨μ,ν,A,T,S,j,?_,hx,hy,hb,suffix_jm_sum_eq_strip hr μ ν T S⟩
  apply invariant_strip h ν.2 T S (fun U => star (coeff G (⟨μ,A,U⟩,j)))
  · exact star_ne_zero.mpr hy
  · exact fun i hi => coeff_invariant G _ (hs i hi) μ A j

end SecantCubic.SignedModel
