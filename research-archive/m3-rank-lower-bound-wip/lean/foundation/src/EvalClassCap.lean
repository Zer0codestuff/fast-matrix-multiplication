import GenericTwoSource
import PolynomialDirections
/-! A generic evaluation class cannot be larger than the literal physical
column-point capacity when distinct narrow coefficients are nonproportional. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Pointcap
variable {K P Q I : Type*} [Field K] [Infinite K]
variable [Fintype Q] [Fintype I]

theorem same_span_of_common_nonzero {a b x : P→K} (hx : x≠0)
    (ha : x∈K ∙ a) (hb : x∈K ∙ b) : (K ∙ a : Submodule K (P→K))=K ∙ b := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp hb
  have hc0 : c≠0 := by intro he; exact hx (by rw [← hc,he,zero_smul])
  have hd0 : d≠0 := by intro he; exact hx (by rw [← hd,he,zero_smul])
  apply le_antisymm <;> apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  · have hh := (Submodule.span K ({b} : Set (P→K))).smul_mem c⁻¹ hb
    rwa [← hc,smul_smul,inv_mul_cancel₀ hc0,one_smul] at hh
  · have hh := (Submodule.span K ({a} : Set (P→K))).smul_mem d⁻¹ ha
    rwa [← hd,smul_smul,inv_mul_cancel₀ hd0,one_smul] at hh

theorem matrix_eval_class_cap
    (A : I→Matrix P Q K) (eta : Q→K)
    (he : ∀ i,(A i).mulVec eta≠0) (hgen : MMRank.MatrixDirectionGeneric A eta)
    (hprop : ∀ i j,i≠j→∀ c : K,A j≠c • A i)
    (hn : ℕ) (hcap : ∀ b : P→K,b≠0→∀ G : Finset I,
      (∀ i∈G,∀ q,(fun p => A i p q)∈K ∙ b)→G.card≤hn)
    (hn2 : 1≤hn) (R : Finset I) (b : P→K) (hb : b≠0)
    (hR : ∀ i∈R,(A i).mulVec eta∈K ∙ b) : R.card≤hn := by
  classical
  by_contra hnR
  have hR2 : 1<R.card := by omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hR2
  have hpair (j : I) (hj : j∈R) (hij : i≠j) :
      ∀ x : Q→K,(A i).mulVec x∈K ∙ b ∧ (A j).mulVec x∈K ∙ b := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hR i hi)
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp (hR j hj)
    have hcross (p q : P) : (A i).mulVec eta p*(A j).mulVec eta q=
        (A i).mulVec eta q*(A j).mulVec eta p := by
      rw [← hc,← hd]
      change c*b p*(d*b q)=c*b q*(d*b p)
      ring
    have hA : (A i).mulVecLin ≠ 0 := by
      intro hz
      apply he i
      exact LinearMap.congr_fun hz eta
    have hlocal : ∀ x,crossProp ((A i).mulVecLin x) ((A j).mulVecLin x) := hgen i j hcross
    rcases pointwise_dependent_maps (A i).mulVecLin (A j).mulVecLin hA hlocal with hP|hL
    · obtain ⟨t,ht⟩ := hP
      exfalso
      apply hprop i j hij t
      ext p q
      have hh := LinearMap.congr_fun ht (Pi.single q 1)
      change (A j).mulVec (Pi.single q 1)=t • (A i).mulVec (Pi.single q 1) at hh
      rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hh
      exact congrFun hh p
    · obtain ⟨a,ha,hL⟩ := hL
      have heq := same_span_of_common_nonzero (he i) (hL eta).1 (hR i hi)
      intro x
      rw [← heq]
      exact hL x
  apply hnR
  apply hcap b hb R
  intro k hk q
  by_cases hki : k=i
  · subst k
    have hh := (hpair j hj hij (Pi.single q 1)).1
    have he : (A i).mulVec (Pi.single q 1)=(fun p=>A i p q) := by funext p; simp [Matrix.mulVec_single_one,Matrix.col,Matrix.transpose_apply]
    rwa [he] at hh
  · have hh := (hpair k hk (Ne.symm hki) (Pi.single q 1)).2
    have he : (A k).mulVec (Pi.single q 1)=(fun p=>A k p q) := by funext p; simp [Matrix.mulVec_single_one,Matrix.col,Matrix.transpose_apply]
    rwa [he] at hh

#print axioms same_span_of_common_nonzero
#print axioms matrix_eval_class_cap
end M3Native
