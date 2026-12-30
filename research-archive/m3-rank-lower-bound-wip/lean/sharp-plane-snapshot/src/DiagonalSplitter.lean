import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! Exact finite diagonal-fibre splitting, characteristic free. The proof
uses interpolation factors with explicitly nonzero denominators. It is the
coordinate-code step needed in the sharp-plane splitter. -/
open scoped BigOperators
namespace M3SharpPlane
variable {K J : Type*} [Field K] [Fintype J]

def diagMul (t v : J → K) : J → K := fun j => t j * v j

noncomputable def fibrePart (t : J→K) (l : K) (v : J→K) : J→K := by
  classical
  exact fun j => if t j=l then v j else 0

/-- If a subspace is invariant under multiplication by t, the product of
any finite family of normalized affine factors in that operator preserves it. -/
theorem affineProduct_mem (D : Submodule K (J→K)) (t v : J→K)
    (hv : v∈D) (hinv : ∀ w∈D, diagMul t w∈D)
    (l : K) (M : Finset K) (hM : ∀ μ∈M, μ≠l) :
    (fun j => (∏ μ ∈ M, (t j-μ)/(l-μ)) * v j)∈D := by
  classical
  induction M using Finset.induction_on with
  | empty =>
      simpa using hv
  | @insert μ N hμN ih =>
      have hN : ∀ τ∈N, τ≠l := fun τ hτ => hM τ (Finset.mem_insert_of_mem hτ)
      let w : J→K := fun j => (∏ τ ∈ N,(t j-τ)/(l-τ))*v j
      have hw : w∈D := ih hN
      have hd : diagMul t w∈D := hinv w hw
      have hs := D.smul_mem (l-μ)⁻¹ (D.sub_mem hd (D.smul_mem μ hw))
      convert hs using 1
      funext j
      simp only [Finset.prod_insert hμN, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, diagMul, w, div_eq_mul_inv]
      ring

/-- An invariant subspace is closed under projection to each eigencoordinate
fibre, without any characteristic or separability hypothesis beyond t
being diagonal. -/
theorem fibrePart_mem (D : Submodule K (J→K)) (t v : J→K)
    (hv : v∈D) (hinv : ∀ w∈D, diagMul t w∈D) (l : K) :
    fibrePart t l v ∈ D := by
  classical
  let M : Finset K := (Finset.univ.image t).erase l
  have hM : ∀ μ∈M, μ≠l := fun μ hμ => (Finset.mem_erase.mp hμ).1
  have h := affineProduct_mem D t v hv hinv l M hM
  convert h using 1
  funext j
  by_cases hj : t j=l
  · simp only [fibrePart, hj, if_true]
    have hp : (∏ μ∈M,(t j-μ)/(l-μ))=1 := by
      apply Finset.prod_eq_one
      intro μ hμ
      rw [hj, div_self (sub_ne_zero.mpr (Ne.symm (hM μ hμ)))]
    simpa only [hj, one_mul] using (congrArg (fun x : K => x * v j) hp).symm
  · simp only [fibrePart, hj, if_false]
    have hm : t j∈M := Finset.mem_erase.mpr ⟨hj,Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩
    have hp : (∏ μ∈M,(t j-μ)/(l-μ))=0 :=
      Finset.prod_eq_zero hm (by simp)
    rw [hp,zero_mul]

/-- Summing the mutually disjoint fibre restrictions recovers the vector. -/
theorem sum_fibrePart [DecidableEq K] (t v : J→K) :
    (∑ l ∈ Finset.univ.image t, fibrePart t l v) = v := by
  classical
  funext j
  simp only [Finset.sum_apply, fibrePart]
  rw [Finset.sum_eq_single (t j)]
  · simp
  · intro μ hμ hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩)).elim

/-- Restriction of an invariant code to a fibre equals its supported code
there, in padded coordinates. -/
def fibreSupported (t : J→K) (l : K) : Submodule K (J→K) where
  carrier := {v | ∀ j, t j≠l → v j=0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb j hj; simp [ha j hj,hb j hj]
  smul_mem' := by intro c a ha j hj; simp [ha j hj]

theorem fibrePart_supported (t v : J→K) (l : K) :
    fibrePart t l v∈fibreSupported t l := by
  classical
  intro j hj
  simp [fibrePart,hj]

theorem fibrePart_eq (t v : J→K) (l : K) (hv : v∈fibreSupported t l) :
    fibrePart t l v=v := by
  classical
  funext j
  by_cases hj : t j=l
  · simp [fibrePart,hj]
  · simp [fibrePart,hj,hv j hj]

theorem invariant_eq_iSup_fibres [DecidableEq K] (D : Submodule K (J→K)) (t : J→K)
    (hinv : ∀ w∈D, diagMul t w∈D) :
    D = ⨆ l : {l // l∈(Finset.univ.image t)}, D ⊓ fibreSupported t l.val := by
  classical
  apply le_antisymm
  · intro v hv
    rw [← sum_fibrePart t v]
    apply Submodule.sum_mem
    intro l hl
    let F : {l // l∈(Finset.univ.image t)} → Submodule K (J→K) :=
      fun l => D ⊓ fibreSupported t l.val
    have hf : fibrePart t l v ∈ F ⟨l,hl⟩ :=
      ⟨fibrePart_mem D t v hv hinv l, fibrePart_supported t v l⟩
    exact le_iSup F ⟨l,hl⟩ hf
  · exact iSup_le (fun _ => inf_le_left)

#print axioms affineProduct_mem
#print axioms fibrePart_mem
#print axioms sum_fibrePart
#print axioms fibrePart_supported
#print axioms fibrePart_eq
#print axioms invariant_eq_iSup_fibres
end M3SharpPlane
