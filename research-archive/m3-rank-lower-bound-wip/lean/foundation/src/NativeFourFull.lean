import NativeFourSupport
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic
/-! Full-aggregate native four-dimensional test bound (algebraically
closed field). -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem generic_coeff_nonzero (T : MatrixTape K P Q S I) (G : Finset I)
    (E : Submodule K (Matrix P S K)) (hn : ∀ i∈G,coeffForm T E i≠0) :
    ∃ A : E, ∀ i∈G, coeffForm T E i A ≠ 0 := by
  have hproper : ∀ i∈G,(coeffForm T E i).ker≠⊤ := by
    intro i hi he
    exact hn i hi (LinearMap.ker_eq_top.mp he)
  obtain ⟨A,hA⟩ := exists_avoid_finset G (fun i => (coeffForm T E i).ker) hproper
  exact ⟨A,fun i hi he => hA i hi (LinearMap.mem_ker.mpr he)⟩

def pencilForm {X : Type*} [AddCommGroup X] [Module K X] (f g : X →ₗ[K] K) (A : X) :
    X →ₗ[K] K := (f A) • g - (g A) • f

theorem pencilForm_nonzero {X : Type*} [AddCommGroup X] [Module K X]
    (f g : X →ₗ[K] K) (A : X) (hf : f A≠0)
    (hn : ∀ c : K,g≠c • f) :
    pencilForm f g A≠0 := by
  intro he
  apply hn (g A/f A)
  apply LinearMap.ext
  intro x
  have hh := LinearMap.congr_fun he x
  change f A*g x-g A*f x=0 at hh
  change g x=(g A/f A)*f x
  apply mul_left_cancel₀ hf
  calc
    f A*g x=g A*f x := sub_eq_zero.mp hh
    _=f A*(g A/f A*f x) := by field_simp [hf] <;> ring

theorem native_four_full_aggregate {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (h4 : Module.finrank K E=4)
    (hc : Module.finrank K (colAggregate E)=3)
    (hr : Module.finrank K (rowAggregate E)=3) :
    11≤G.card := by
  classical
  by_contra hn
  let G' := supportUnion T G E
  have hG' := supportUnion_supported G E hE
  have hG'n := supportUnion_form_nonzero T G E
  have hG'c := Finset.card_le_card (supportUnion_subset T G E)
  change G'.card≤G.card at hG'c
  have h10 : G'.card≤10 := by omega
  obtain ⟨A,hA⟩ := generic_coeff_nonzero T G' E hG'n
  have hAA : activeSlice T A.val=G' := by
    apply Finset.Subset.antisymm (activeSlice_subset G' hG' A.property)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,hA i hi⟩
  have hA_dim := native_test_active_loss h G' E hG' A.val A.property
  rw [hq,hc,hr,hAA,Nat.sub_self,add_zero] at hA_dim
  have hAmax := Submodule.finrank_le A.val.mulVecLin.range
  rw [Module.finrank_fintype_fun_eq_card,hp] at hAmax
  have hA_r : Module.finrank K A.val.mulVecLin.range=3 := by omega
  have hsurj : Function.Surjective A.val.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card,hp,hA_r]
  have hdim : Module.finrank K (S→K)=Module.finrank K (P→K) := by
    simp [Module.finrank_fintype_fun_eq_card,hp,hs]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  let L := LinearEquiv.ofBijective A.val.mulVecLin ⟨hinj,hsurj⟩
  let F : I×I → E →ₗ[K] K := fun ij => pencilForm (coeffForm T E ij.1) (coeffForm T E ij.2) A
  let J := (G'.product G').filter (fun ij => ij.1≠ij.2)
  have hJ : ∀ ij∈J,(F ij).ker≠⊤ := by
    intro ij hij he
    have him := Finset.mem_filter.mp hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp him.1
    exact pencilForm_nonzero _ _ A (hA ij.1 hi)
      (four_form_nonproportional h hp hq hs G' E hG' h4 h10 ij.1 ij.2 hi hj him.2
        (hG'n ij.1 hi)) (LinearMap.ker_eq_top.mp he)
  obtain ⟨D,hD⟩ := exists_avoid_finset J (fun ij => (F ij).ker) hJ
  have hcross : ∀ i∈G',∀ j∈G',i≠j→
      coeffForm T E i A*coeffForm T E j D-coeffForm T E j A*coeffForm T E i D≠0 := by
    intro i hi j hj hij he
    exact hD (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hij⟩)
      (LinearMap.mem_ker.mpr he)
  let D' : Module.End K (S→K) := L.symm.toLinearMap.comp D.val.mulVecLin
  have hSnon : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  letI : Inhabited S := ⟨Classical.choice hSnon⟩
  letI : Nontrivial (S→K) := Pi.nontrivial
  obtain ⟨μ,hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K D'
  have hev : D'.HasEigenvalue μ := (Module.End.hasEigenvalue_iff_mem_spectrum).mpr hμ
  obtain ⟨v,hv⟩ := hev.exists_hasEigenvector
  have hv0 : v≠0 := hv.2
  have hv1 : D' v=μ • v := Module.End.mem_eigenspace_iff.mp hv.1
  have he : D.val.mulVecLin v=μ • A.val.mulVecLin v := by
    have hh := congrArg L hv1
    change L (L.symm (D.val.mulVecLin v)) = L (μ • v) at hh
    rw [LinearEquiv.apply_symm_apply,map_smul] at hh
    exact hh
  let Z : E := D-μ • A
  have hZker : Z.val.mulVecLin.ker≠⊥ := by
    intro hbot
    have hm : v∈Z.val.mulVecLin.ker := by
      apply LinearMap.mem_ker.mpr
      change (D.val-μ • A.val).mulVec v=0
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec]
      exact sub_eq_zero.mpr he
    rw [hbot,Submodule.mem_bot] at hm
    exact hv0 hm
  have hZnull : 0<Module.finrank K Z.val.mulVecLin.ker := by
    by_contra h0
    exact hZker (Submodule.finrank_eq_zero.mp (by omega))
  have hZrank := LinearMap.finrank_range_add_finrank_ker Z.val.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card,hs] at hZrank
  have hZsub := activeSlice_subset G' hG' Z.property
  have hmiss : (G' \ activeSlice T Z.val).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    obtain ⟨hiG,hi0⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hjG,hj0⟩ := Finset.mem_sdiff.mp hj
    have hiZ : coeffForm T E i Z=0 := by
      by_contra hz
      exact hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hz⟩)
    have hjZ : coeffForm T E j Z=0 := by
      by_contra hz
      exact hj0 (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hz⟩)
    have hiD : coeffForm T E i D=μ*coeffForm T E i A := by
      simpa [Z,map_sub,map_smul,smul_eq_mul,sub_eq_zero] using hiZ
    have hjD : coeffForm T E j D=μ*coeffForm T E j A := by
      simpa [Z,map_sub,map_smul,smul_eq_mul,sub_eq_zero] using hjZ
    apply hcross i hiG j hjG hij
    rw [hiD,hjD]
    ring
  rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hZsub] at hmiss
  have hZ := native_test_active_loss h G' E hG' Z.val Z.property
  rw [hq,hc,hr] at hZ
  omega

#print axioms generic_coeff_nonzero
#print axioms native_four_full_aggregate
end M3Native
