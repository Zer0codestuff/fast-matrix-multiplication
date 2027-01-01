import ThreeColumnNoHyperplane
/-! Literal column-plane consequence of all-vector evaluation rank≤2. -/
open scoped BigOperators
namespace M3Foundation
variable {K : Type*} [Field K] [Infinite K]

def evalColSpace (L : Submodule K (Matrix (Fin 3) (Fin 3) K)) (i : Fin 3) :
    Submodule K (V3 K) := (evalOn L (Pi.single i (1 : K))).range

noncomputable def colEmbedding (L : Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    L →ₗ[K] (∀ i, evalColSpace L i) := by
  classical
  exact {
    toFun X i := ⟨fun p => X.val p i, by
      refine ⟨X,?_⟩
      change X.val.mulVec (Pi.single i 1) = _
      funext p
      simp [Matrix.mulVec_single_one,Matrix.col,Matrix.transpose_apply]⟩
    map_add' X Y := by
      funext i
      apply Subtype.ext
      rfl
    map_smul' a X := by
      funext i
      apply Subtype.ext
      rfl }

theorem colEmbedding_injective (L : Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    Function.Injective (colEmbedding L) := by
  intro X Y h
  apply Subtype.ext
  ext p i
  exact congrArg (fun f : ∀ i, evalColSpace L i => (f i : V3 K) p) h

theorem coordinateSum_colEmbedding (L : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (t : V3 K) :
    (coordinateSum (evalColSpace L) t).comp (colEmbedding L) = evalOn L t := by
  apply LinearMap.ext
  intro X
  funext p
  change (∑ i, t i • (fun q => X.val q i)) p = X.val.mulVec t p
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,mul_comm]

theorem evalPlane_commonImage
    (L : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hL : 5 ≤ Module.finrank K L)
    (hEval : ∀ t : V3 K, Module.finrank K (evalOn L t).range ≤ 2) :
    ∃ H : Submodule K (V3 K), Module.finrank K H ≤ 2 ∧
      ∀ X∈L, ∀ i : Fin 3, (fun p => X p i) ∈ H := by
  classical
  let H := evalColSpace L
  let J := colEmbedding L
  let M := J.range
  have hm : 5 ≤ Module.finrank K M := by
    change 5 ≤ Module.finrank K J.range
    rwa [LinearMap.finrank_range_of_inj (f := J) (colEmbedding_injective L)]
  have hH (i : Fin 3) : Module.finrank K (H i) ≤ 2 := hEval (Pi.single i 1)
  have hproj : ∀ i, ∀ v : H i, ∃ x ∈ M, x i=v := by
    intro i v
    obtain ⟨X,hX⟩ := v.property
    refine ⟨J X,⟨X,rfl⟩,?_⟩
    apply Subtype.ext
    change (fun p => X.val p i) = v.val
    change X.val.mulVec (Pi.single i 1) = v.val at hX
    rw [Matrix.mulVec_single_one] at hX
    exact hX
  have hsmall (t : V3 K) : Module.finrank K (M.map (coordinateSum H t)) ≤ 2 := by
    have he : M.map (coordinateSum H t) = (evalOn L t).range := by
      change J.range.map (coordinateSum H t) = _
      rw [← LinearMap.range_comp,coordinateSum_colEmbedding]
    rw [he]
    exact hEval t
  let Hsum := H 0 ⊔ H 1 ⊔ H 2
  have hproper : Hsum ≠ ⊤ := threeColumn_sum_not_full H M hH hm hproj hsmall
  have hdim : Module.finrank K Hsum ≤ 2 := by
    have hh := Submodule.finrank_mono (show Hsum ≤ ⊤ from le_top)
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    by_contra! hn
    apply hproper
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega
  refine ⟨Hsum,hdim,?_⟩
  intro X hx i
  have hv : (fun p => X p i) ∈ H i := (J ⟨X,hx⟩ i).property
  fin_cases i
  · exact (show H 0≤Hsum from le_sup_left.trans le_sup_left) hv
  · exact (show H 1≤Hsum from le_sup_right.trans le_sup_left) hv
  · exact (show H 2≤Hsum from le_sup_right) hv

#print axioms evalPlane_commonImage
end M3Foundation
