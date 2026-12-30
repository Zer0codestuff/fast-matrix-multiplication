import ExteriorMasks
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

/-! Restriction projections for a split code and its relation-space quotient. -/
open scoped BigOperators
namespace M3SharpPlane
open M3Native
variable {K J X Y:Type*} [Field K] [Fintype J]
variable [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

noncomputable def fibreLin (t:J→K) (l:K) : (J→K)→ₗ[K] (J→K) where
  toFun := fibrePart t l
  map_add' := by
    intro a b
    classical
    funext j
    by_cases h:t j=l <;> simp [fibrePart,h]
  map_smul' := by
    intro a b
    classical
    funext j
    by_cases h:t j=l <;> simp [fibrePart,h]

theorem fibreLin_range (t:J→K) (l:K) :
    (fibreLin t l).range=fibreSupported t l := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact fibrePart_supported t w l
  · intro hv
    exact ⟨v,fibrePart_eq t v l hv⟩

theorem fibreLin_diagLin (t u:J→K) (l:K) (v:J→K) :
    fibreLin t l (diagLin u v)=diagLin u (fibreLin t l v) := by
  classical
  funext j
  by_cases hj:t j=l <;> simp [fibreLin,diagLin,diagMul,fibrePart,hj]

noncomputable def fibreEquiv (t:J→K) (l:K) :
    fibreSupported t l ≃ₗ[K] ({j // t j=l}→K) := by
  classical
  refine
    { toFun := fun v j=>v.val j.val
      invFun := fun v=>⟨fun j=>if h:t j=l then v ⟨j,h⟩ else 0,?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro v w
    rfl
  · intro a v
    rfl
  · intro j hj
    simp [hj]
  · intro v
    apply Subtype.ext
    funext j
    by_cases hj:t j=l
    · simp [hj]
    · exact (dif_neg hj).trans (v.property j hj).symm
  · intro v
    funext j
    simp [j.property]

theorem fibreSupported_finrank (t:J→K) (l:K) :
    Module.finrank K (fibreSupported t l)=Nat.card {j // t j=l} := by
  classical
  rw [(fibreEquiv t l).finrank_eq,Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]

theorem diag_map_fibreSupported (t u:J→K) (l:K) (hu:∀ j,u j≠0) :
    (fibreSupported t l).map (diagLin u)=fibreSupported t l := by
  classical
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    intro j hj
    change u j*w j=0
    rw [hw j hj,mul_zero]
  · intro hv
    refine ⟨fun j=>(u j)⁻¹*v j,?_,?_⟩
    · intro j hj
      simp [hv j hj]
    · funext j
      change u j*((u j)⁻¹*v j)=v j
      rw [←mul_assoc,mul_inv_cancel₀ (hu j),one_mul]

theorem diag_map_intersection_finrank (D E:Submodule K (J→K)) (u t:J→K)
    (l:K) (hu:∀ j,u j≠0) (hDE:D.map (diagLin u)=E) :
    Module.finrank K (↥(D ⊓ fibreSupported t l)) =
      Module.finrank K (↥(E ⊓ fibreSupported t l)) := by
  have hf := (Submodule.equivMapOfInjective _ (diagLin_injective u hu)
    (D ⊓ fibreSupported t l)).finrank_eq
  rw [Submodule.map_inf _ (diagLin_injective u hu),hDE,diag_map_fibreSupported t u l hu] at hf
  exact hf

theorem map_fibre_rank [Module.Finite K Y] (w:(J→K)→ₗ[K] Y)
    (t:J→K) (l:K) :
    Module.finrank K ((fibreSupported t l).map w)+
      Module.finrank K (↥(w.ker ⊓ fibreSupported t l)) =
      Nat.card {j // t j=l} := by
  let f := w.domRestrict (fibreSupported t l)
  have he : f.range=(fibreSupported t l).map w := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  have hk : f.ker.map (fibreSupported t l).subtype=w.ker ⊓ fibreSupported t l := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · intro hx
      exact ⟨⟨x,hx.2⟩,hx.1,rfl⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  have hker := (Submodule.equivMapOfInjective (fibreSupported t l).subtype
    Subtype.val_injective f.ker).finrank_eq
  rw [hk] at hker
  rw [he,hker,fibreSupported_finrank] at hdim
  exact hdim

/-- The fibre projection on a coordinate code descends through its
relation-space quotient whenever the relation space is fibre invariant. -/
noncomputable def quotientFibre (w:(J→K)→ₗ[K] Y) (t:J→K) (l:K)
    (hw:∀ v∈w.ker,fibreLin t l v∈w.ker) : w.range→ₗ[K] Y :=
  (w.ker.liftQ (w.comp (fibreLin t l)) (by
    intro v hv
    exact hw v hv)).comp w.quotKerEquivRange.symm.toLinearMap

theorem quotientFibre_apply (w:(J→K)→ₗ[K] Y) (t:J→K) (l:K)
    (hw:∀ v∈w.ker,fibreLin t l v∈w.ker)
    (v:J→K) (hv:w v∈w.range) :
    quotientFibre w t l hw ⟨w v,hv⟩=w (fibreLin t l v) := by
  simp [quotientFibre,LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- An ambient linear extension of the quotient fibre projection. -/
theorem exists_quotientFibre_extension (w:(J→K)→ₗ[K] Y) (t:J→K) (l:K)
    (hw:∀ v∈w.ker,fibreLin t l v∈w.ker) :
    ∃ f:Y→ₗ[K] Y,∀ v:J→K,f (w v)=w (fibreLin t l v) := by
  obtain ⟨C,hC⟩ := Submodule.exists_isCompl w.range
  let f := (quotientFibre w t l hw).comp (w.range.projectionOnto C hC)
  refine ⟨f,fun v=>?_⟩
  change quotientFibre w t l hw (w.range.projectionOnto C hC (w v))=_
  rw [Submodule.projectionOnto_apply_of_mem_left hC ⟨v,rfl⟩]
  exact quotientFibre_apply w t l hw v _

/-- Pull a fibre projection back to the physical source of an injective
coefficient map. -/
noncomputable def sourceFibre (f:X→ₗ[K] (J→K)) (hf:Function.Injective f)
    (t:J→K) (l:K) (h:∀ v∈f.range,fibreLin t l v∈f.range) : X→ₗ[K] X :=
  (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
    ((fibreLin t l).comp f |>.codRestrict f.range (fun x=>h (f x) ⟨x,rfl⟩))

theorem sourceFibre_coeff (f:X→ₗ[K] (J→K)) (hf:Function.Injective f)
    (t:J→K) (l:K) (h:∀ v∈f.range,fibreLin t l v∈f.range) (x:X) :
    f (sourceFibre f hf t l h x)=fibreLin t l (f x) := by
  exact congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply
    (⟨fibreLin t l (f x),h (f x) ⟨x,rfl⟩⟩:f.range))

theorem sourceFibre_map_range (f:X→ₗ[K] (J→K)) (hf:Function.Injective f)
    (t:J→K) (l:K) (h:∀ v∈f.range,fibreLin t l v∈f.range) :
    (sourceFibre f hf t l h).range.map f=f.range ⊓ fibreSupported t l := by
  ext v
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    rw [sourceFibre_coeff]
    exact ⟨h (f x) ⟨x,rfl⟩,fibrePart_supported t (f x) l⟩
  · rintro ⟨⟨x,rfl⟩,hx⟩
    refine ⟨sourceFibre f hf t l h x,⟨x,rfl⟩,?_⟩
    rw [sourceFibre_coeff]
    exact fibrePart_eq t (f x) l hx

#print axioms fibreLin
#print axioms fibreLin_diagLin
#print axioms fibreEquiv
#print axioms fibreSupported_finrank
#print axioms diag_map_intersection_finrank
#print axioms map_fibre_rank
#print axioms quotientFibre_apply
#print axioms exists_quotientFibre_extension
#print axioms sourceFibre_coeff
#print axioms sourceFibre_map_range
end M3SharpPlane
