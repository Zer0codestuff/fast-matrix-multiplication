import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
/-! Reusable exact algebra for ordinary matrix-multiplication decompositions.
No rank-22 theorem asserted in this module. -/
open scoped BigOperators
namespace M3Foundation
universe u v w
variable {K : Type u} [Field K]
variable {I : Type v} [Fintype I]
variable {X : Type w} [AddCommGroup X] [Module K X]

/-- A linear coefficient space invariant under every diagonal action
associated with a family of scalar forms. -/
def DiagInvariant (p : I → X →ₗ[K] K) (M : Submodule K (I → K)) : Prop :=
  ∀ a : X, ∀ x ∈ M, (fun i => p i a * x i) ∈ M

/-- Projection to one literal equality class of the diagonal family. -/
noncomputable def classMask (p : I → X →ₗ[K] K) (i : I) (x : I → K) : I → K := by
  classical
  exact fun j => if p j = p i then x j else 0

omit [Fintype I] in
theorem affine_diagonal_mem {p : I → X →ₗ[K] K} {M : Submodule K (I → K)}
    (h : DiagInvariant p M) (a : X) (c d : K) (x : I → K) (hx : x ∈ M) :
    (fun i => d * (p i a - c) * x i) ∈ M := by
  have hm := M.smul_mem d (M.sub_mem (h a x hx) (M.smul_mem c hx))
  convert hm using 1
  ext i
  simp [Pi.smul_apply, smul_eq_mul, sub_mul, mul_sub, mul_assoc]

/-- Every invariant space splits under the coordinate projector onto an
equality class. The proof uses a product of affine diagonal actions, not a
generic separator, and hence works over every field. -/
theorem classMask_mem {p : I → X →ₗ[K] K} {M : Submodule K (I → K)}
    (h : DiagInvariant p M) (i : I) (x : I → K) (hx : x ∈ M) :
    classMask p i x ∈ M := by
  classical
  let J : Finset I := Finset.univ.filter (fun j => p j ≠ p i)
  have hsep : ∀ j : I, p j ≠ p i → ∃ a : X, p i a ≠ p j a := by
    intro j hj
    by_contra! hn
    apply hj
    ext a
    exact (hn a).symm
  let a : I → X := fun j => if hj : p j ≠ p i then Classical.choose (hsep j hj) else 0
  have ha (j : I) (hj : j ∈ J) : p i (a j) ≠ p j (a j) := by
    have hn : p j ≠ p i := (Finset.mem_filter.mp hj).2
    simpa [a, hn] using Classical.choose_spec (hsep j hn)
  let f : I → I → K := fun j k =>
    (p i (a j) - p j (a j))⁻¹ * (p k (a j) - p j (a j))
  have hf (S : Finset I) : (fun k => (∏ j ∈ S, f j k) * x k) ∈ M := by
    induction S using Finset.induction_on with
    | empty => simpa using hx
    | @insert j S hj ih =>
      have hh := affine_diagonal_mem h (a j) (p j (a j))
        ((p i (a j) - p j (a j))⁻¹) _ ih
      convert hh using 1
      ext k
      rw [Finset.prod_insert hj]
      simp [f, mul_assoc]
  convert hf J using 1
  ext k
  unfold classMask
  by_cases hk : p k = p i
  · simp only [hk, ite_true]
    have hone : (∏ j ∈ J, f j k) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [f, hk, sub_ne_zero.mpr (ha j hj)]
    rw [hone, one_mul]
  · rw [if_neg hk]
    have hj : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have he : f k k = 0 := by simp [f]
    have hz : (∏ j ∈ J, f j k) = 0 := Finset.prod_eq_zero hj he
    rw [hz, zero_mul]

/-- The corresponding literal relation splitter for a coefficient map. -/
theorem class_relation_split {p : I → X →ₗ[K] K} {Y : Type*}
    [AddCommGroup Y] [Module K Y] (L : (I → K) →ₗ[K] Y)
    (h : DiagInvariant p L.ker) (i : I) (x : I → K) (hx : L x = 0) :
    L (classMask p i x) = 0 :=
  LinearMap.mem_ker.mp (classMask_mem h i x (LinearMap.mem_ker.mpr hx))

/-- Saturation identifies the coefficient relation bank exactly, rather than
only including it. This is the rank-nullity hinge of the plane splitter. -/
theorem invariant_kernel_of_saturation {Y : Type*} [AddCommGroup Y] [Module K Y]
    (p : I → X →ₗ[K] K) (L : (I → K) →ₗ[K] Y) (N : Submodule K (I → K))
    (hle : N ≤ L.ker) (hd : Module.finrank K L.ker ≤ Module.finrank K N)
    (h : ∀ a : X, ∀ x ∈ N, L (fun i => p i a * x i) = 0) :
    DiagInvariant p L.ker := by
  have hN : N = L.ker := Submodule.eq_of_le_of_finrank_le hle hd
  intro a x hx
  exact LinearMap.mem_ker.mpr (h a x (hN.symm ▸ hx))

/-- The class projection as a linear endomorphism. -/
noncomputable def classProj (p : I → X →ₗ[K] K) (i : I) :
    (I → K) →ₗ[K] (I → K) where
  toFun := classMask p i
  map_add' x y := by
    classical
    ext j
    by_cases hj : p j = p i <;> simp [classMask, hj]
  map_smul' c x := by
    classical
    ext j
    by_cases hj : p j = p i <;> simp [classMask, hj]

omit [Fintype I] in
theorem classProj_idempotent (p : I → X →ₗ[K] K) (i : I) (x : I → K) :
    classProj p i (classProj p i x) = classProj p i x := by
  classical
  ext j
  change classMask p i (classMask p i x) j = classMask p i x j
  by_cases hj : p j = p i <;> simp [classMask, hj]

/-- Even if the literal factors inside a class are dependent, its image
space is disjoint from the span of *all* other classes. This is the
direct-bank splitting used at plane saturation. -/
theorem class_range_disjoint {Y : Type*} [AddCommGroup Y] [Module K Y]
    (p : I → X →ₗ[K] K) (L : (I → K) →ₗ[K] Y)
    (h : DiagInvariant p L.ker) (i : I) :
    Disjoint (L.comp (classProj p i)).range
      (L.comp (LinearMap.id - classProj p i)).range := by
  rw [Submodule.disjoint_def]
  intro z hz hz'
  obtain ⟨x,hx⟩ := hz
  obtain ⟨y,hy⟩ := hz'
  let P := classProj p i
  have hL : L (P x - (y - P y)) = 0 := by
    simp only [map_sub]
    have e₁ : L (P x) = z := hx
    have e₂ : L (y - P y) = z := hy
    rw [map_sub] at e₂
    rw [e₁, e₂, sub_self]
  have he := class_relation_split L h i (P x - (y - P y)) hL
  change L (P (P x - (y - P y))) = 0 at he
  have idem_x : P (P x) = P x := classProj_idempotent p i x
  have idem_y : P (P y) = P y := classProj_idempotent p i y
  simp only [map_sub, idem_x, idem_y, sub_self, sub_zero] at he
  exact hx.symm.trans he

/-- The two literal banks span the full range of the coefficient map. -/
theorem class_range_sup {Y : Type*} [AddCommGroup Y] [Module K Y]
    (p : I → X →ₗ[K] K) (L : (I → K) →ₗ[K] Y) (i : I) :
    (L.comp (classProj p i)).range ⊔
      (L.comp (LinearMap.id - classProj p i)).range = L.range := by
  let P := classProj p i
  apply le_antisymm
  · apply sup_le
    · rintro z ⟨x,rfl⟩
      exact ⟨P x,rfl⟩
    · rintro z ⟨x,rfl⟩
      exact ⟨x - P x,rfl⟩
  · rintro z ⟨x,rfl⟩
    have h₁ : L (P x) ∈ (L.comp P).range := ⟨x,rfl⟩
    have h₂ : L (x - P x) ∈ (L.comp (LinearMap.id - P)).range := ⟨x,rfl⟩
    have hm := Submodule.add_mem_sup h₁ h₂
    simpa [map_sub, add_sub_cancel_left] using hm

/-- Interpolation by a linear map on any finite or infinite independent
family, using a basis of the span and extension to the ambient space. -/
theorem linear_interpolate {J V Y : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    {v : J → V} (hv : LinearIndependent K v) (w : J → Y) :
    ∃ g : V →ₗ[K] Y, ∀ j, g (v j) = w j := by
  let b := Module.Basis.span hv
  let f := b.constr K w
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨g, ?_⟩
  intro j
  have he := LinearMap.congr_fun hg (b j)
  have he' : g (v j) = f (b j) := by
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, b, Module.Basis.coe_span_apply] using he
  rw [he']
  exact Module.Basis.constr_basis b K w j

/-- Exact graph deletion (the substitution operation). A color-zero
projection of every target allows independent coefficient images to be
interpolated and deleted without changing the projected target. The
coefficient functions are arbitrary; the tensor application takes them to
products of two linear forms. -/
theorem graph_delete [DecidableEq I] {V Y Z Test : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z]
    (w : I → V) (c : Test → I → K) (T : Test → V)
    (exact_sum : ∀ t, ∑ i, c t i • w i = T t)
    (P : V →ₗ[K] Y) (Q : V →ₗ[K] Z) (zero_target : ∀ t, Q (T t) = 0)
    (J : Finset I) (ind : LinearIndependent K (fun i : {i // i ∈ J} => Q (w i))) :
    ∃ w' : I → Y, (∀ i ∈ J, w' i = 0) ∧
      ∀ t, ∑ i ∈ Finset.univ.filter (fun i => i ∉ J), c t i • w' i = P (T t) := by
  classical
  obtain ⟨G,hG⟩ := linear_interpolate ind (fun i : {i // i ∈ J} => P (w i))
  let L := P - G.comp Q
  let w' := fun i => L (w i)
  have hz (i) (hi : i ∈ J) : w' i = 0 := by
    have he := hG ⟨i,hi⟩
    simp only [w', L, LinearMap.sub_apply, LinearMap.comp_apply]
    exact sub_eq_zero.mpr he.symm
  refine ⟨w', hz, ?_⟩
  intro t
  have hsum : ∑ i, c t i • w' i = P (T t) := by
    calc
      ∑ i, c t i • w' i = L (∑ i, c t i • w i) := by
        simp [w', map_sum, map_smul]
      _ = P (T t) := by
        rw [exact_sum]
        simp [L, zero_target]
  rw [← hsum]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hnot
  have hi : i ∈ J := by
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩)
  rw [hz i hi, smul_zero]

#print axioms invariant_kernel_of_saturation
#print axioms class_range_disjoint
#print axioms class_range_sup
#print axioms classMask_mem
#print axioms class_relation_split
#print axioms linear_interpolate
#print axioms graph_delete
end M3Foundation
