import PlaneExterior
import GenericAvoidance

/-! Normalized exterior-coordinate masks and invariant subspace fibres. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K J X : Type*} [Field K] [Fintype J]
variable [AddCommGroup X] [Module K X]

def diagLin (t:J→K) : (J→K)→ₗ[K] (J→K) where
  toFun := diagMul t
  map_add' v w := by
    funext j
    simp [diagMul,mul_add]
  map_smul' c v := by
    funext j
    simp [diagMul,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem diagLin_injective (t:J→K) (ht:∀ j,t j≠0) :
    Function.Injective (diagLin t) := by
  intro v w hv
  funext j
  exact mul_left_cancel₀ (ht j) (congrFun hv j)

theorem diagLin_mul (u v:J→K) :
    (diagLin u).comp (diagLin v)=diagLin (fun j=>u j*v j) := by
  ext w j
  change u j*(v j*w j)=(u j*v j)*w j
  ring

theorem diagLin_cancel (u:J→K) (hu:∀ j,u j≠0) (v:J→K) :
    diagLin u (diagMul (fun j=>v j/u j) (fun j=>1))=v := by
  funext j
  change u j*((v j/u j)*1)=v j
  field_simp [hu j]

theorem proper_ker_of_ne_zero (f:X→ₗ[K] K) (hf:f≠0) :
    f.ker≠⊤ := fun h=>hf (LinearMap.ker_eq_top.mp h)

/-- Choose two full masks whose ratios separate exactly the normalized
linear forms. This uses infinite-field finite-subspace avoidance. -/
theorem exists_separating_masks [Infinite K] (p:J→X→ₗ[K] K) (hp:∀ j,p j≠0) :
    ∃ x y:X, (∀ j,p j x≠0) ∧ (∀ j,p j y≠0) ∧
      ∀ i j, p i y / p i x = p j y / p j x ↔
        (p i x)⁻¹ • p i = (p j x)⁻¹ • p j := by
  classical
  obtain ⟨x,hx⟩ := exists_avoid_fintype (fun j=>(p j).ker)
    (fun j=>proper_ker_of_ne_zero (p j) (hp j))
  have hx0 (j:J) : p j x≠0 := fun hz=>hx j (LinearMap.mem_ker.mpr hz)
  let q : J→X→ₗ[K] K := fun j=>(p j x)⁻¹ • p j
  let L : Sum J {ij:J×J // q ij.1≠q ij.2} → Submodule K X :=
    Sum.elim (fun j=>(p j).ker) (fun ij=>(q ij.val.1-q ij.val.2).ker)
  have hL (i:Sum J {ij:J×J // q ij.1≠q ij.2}) : L i≠⊤ := by
    cases i with
    | inl j => exact proper_ker_of_ne_zero (p j) (hp j)
    | inr ij => exact proper_ker_of_ne_zero _ (sub_ne_zero.mpr ij.property)
  obtain ⟨y,hy⟩ := exists_avoid_fintype L hL
  refine ⟨x,y,hx0,(fun j hz=>hy (Sum.inl j) (LinearMap.mem_ker.mpr hz)),?_⟩
  intro i j
  have he (j:J) : q j y=p j y/p j x := by
    change (p j x)⁻¹*p j y=_
    rw [div_eq_mul_inv,mul_comm]
  rw [←he,←he]
  change q i y=q j y ↔ q i=q j
  constructor
  · intro hij
    by_contra hn
    have hzero : (q i-q j) y=0 := by
      rw [LinearMap.sub_apply,hij,sub_self]
    exact hy (Sum.inr ⟨(i,j),hn⟩) (LinearMap.mem_ker.mpr hzero)
  · intro h
    rw [h]

/-- If two invertible diagonal rescalings of a code are the same kernel,
their ratio is a diagonal symmetry of that code. -/
theorem ratio_invariance (D E:Submodule K (J→K)) (u v:J→K)
    (hu:∀ j,u j≠0)
    (hDu:D.map (diagLin u)=E) (hDv:D.map (diagLin v)=E) :
    ∀ w∈D,diagMul (fun j=>v j/u j) w∈D := by
  intro w hw
  have hmem : diagLin v w ∈ D.map (diagLin u) := by
    rw [hDu,←hDv]
    exact ⟨w,hw,rfl⟩
  obtain ⟨z,hz,hzv⟩ := hmem
  have he : z=diagMul (fun j=>v j/u j) w := by
    apply diagLin_injective u hu
    rw [hzv]
    funext j
    change v j*w j=u j*((v j/u j)*w j)
    field_simp [hu j]
  rw [←he]
  exact hz

theorem common_rescaling_fibres [DecidableEq K] (D E:Submodule K (J→K))
    (u v:J→K) (hu:∀ j,u j≠0)
    (hDu:D.map (diagLin u)=E) (hDv:D.map (diagLin v)=E) :
    D=⨆ l:{l // l∈Finset.univ.image (fun j=>v j/u j)},
      D ⊓ fibreSupported (fun j=>v j/u j) l.val :=
  invariant_eq_iSup_fibres D _ (ratio_invariance D E u v hu hDu hDv)

#print axioms diagLin_injective
#print axioms diagLin_mul
#print axioms exists_separating_masks
#print axioms ratio_invariance
#print axioms common_rescaling_fibres
end M3SharpPlane
