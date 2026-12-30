import SecantCubic.SupportedStrip

/-!
# Branch projections inside arbitrary representations

A diagonal matrix unit on an invariant vector detects a horizontal strip.
It also factors through the central projector of the remaining prefix.
-/
noncomputable section
namespace SecantCubic.YoungIdem
open Finset Equiv Matrix YD YoungOrth YoungRep YoungPieri SignedModel CoxeterPerm
open scoped Classical ComplexConjugate

variable {N r m : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
variable (ρ : Perm (Fin N) →* Module.End ℂ W) (μ : YDiag N)

theorem matrixUnit_mul_rho (τ : Perm (Fin N)) (T U : SYT μ.1) :
    matrixUnit ρ μ T U * ρ τ = ∑ V, yMatN μ τ U V • matrixUnit ρ μ T V := by
  unfold matrixUnit
  rw [Algebra.smul_mul_assoc, Finset.sum_mul]
  simp_rw [smul_comm (yMatN μ τ U _) ((Fintype.card (SYT μ.1) : ℂ) / (N.factorial : ℂ))]
  rw [← Finset.smul_sum]
  congr 1
  have h1 : ∑ σ : Perm (Fin N), (conj (yMatN μ σ T U) • ρ σ) * ρ τ =
      ∑ σ' : Perm (Fin N), conj (yMatN μ (σ' * τ⁻¹) T U) • ρ σ' := by
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    rw [Equiv.coe_mulRight,Algebra.smul_mul_assoc,← map_mul,mul_inv_cancel_right]
  rw [h1]
  have h2 (σ : Perm (Fin N)) :
      conj (yMatN μ (σ * τ⁻¹) T U) • ρ σ =
      ∑ V, yMatN μ τ U V • (conj (yMatN μ σ T V) • ρ σ) := by
    rw [yMatN_mul,yMatN_inv,Matrix.mul_apply,map_sum,Finset.sum_smul]
    refine sum_congr rfl fun V _ => ?_
    rw [map_mul,conjTranspose_apply,RCLike.star_def,starRingEnd_self_apply,smul_smul,mul_comm]
  simp_rw [h2]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (Finset.smul_sum).symm

theorem unit_central (T U : SYT μ.1) (ν : YDiag N) :
    matrixUnit ρ μ T U * centralIdem ρ ν =
      if μ = ν then matrixUnit ρ μ T U else 0 := by
  rw [centralIdem_eq_sum_matrixUnit,Finset.mul_sum]
  by_cases h : μ = ν
  · subst ν
    rw [sum_eq_single U]
    · simp [matrixUnit_mul]
    · intro V _ hV
      simp [matrixUnit_mul,Ne.symm hV]
    · simp
  · simp [matrixUnit_mul,h]

def prefixRep (h : r ≤ N) : Perm (Fin r) →* Module.End ℂ W where
  toFun π := ρ (embedLeft h π)
  map_one' := by
    have e : embedLeft h 1 = 1 := by ext a; simp [embedLeft]
    rw [e,map_one]
  map_mul' σ π := by rw [embedLeft_mul,map_mul]

/-- Every matrix row transforms as the corresponding Young representation. -/
def unitRow (A : SYT μ.1) (ℓ : W →ₗ[ℂ] ℂ) : W →ₗ[ℂ] (SYT μ.1 → ℂ) where
  toFun x U := ℓ (matrixUnit ρ μ A U x)
  map_add' x y := by funext U; simp
  map_smul' z x := by funext U; simp

theorem unitRow_equivariant (A : SYT μ.1) (ℓ : W →ₗ[ℂ] ℂ) (x : W) (π : Perm (Fin N)) :
    unitRow ρ μ A ℓ (ρ π x) = yMatN μ π *ᵥ unitRow ρ μ A ℓ x := by
  funext T
  change ℓ ((matrixUnit ρ μ A T * ρ π) x) = _
  rw [matrixUnit_mul_rho]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul,
    mulVec,dotProduct,unitRow,LinearMap.coe_mk,AddHom.coe_mk]

theorem prefix_action (hr : r ≤ N) (ν : YDiag r) (hn : ν.1 ≤ μ.1) (S : SkewSYT ν.1 μ.1)
    (v : SYT μ.1 → ℂ) (π : Perm (Fin r)) (T : SYT ν.1) :
    (yMatN μ (embedLeft hr π) *ᵥ v) (glue hn T S) =
      (yMatN ν π *ᵥ fun U => v (glue hn U S)) T := by
  have hi : Function.Injective (fun U => glue hn U S) := by
    intro U V he
    have h := (branchEquiv hr μ).symm.injective
      (a₁ := ⟨⟨ν,hn⟩,U,S⟩) (a₂ := ⟨⟨ν,hn⟩,V,S⟩) he
    exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).1
  symm
  unfold Matrix.mulVec dotProduct
  refine Fintype.sum_of_injective (fun U => glue hn U S) hi _ _ ?_ ?_
  · intro U hu
    obtain ⟨⟨⟨τ,hτ⟩,V,B⟩,rfl⟩ := (branchEquiv hr μ).symm.surjective U
    change yMatN μ _ _ (glue hτ V B) * _ = 0
    rw [yMatN_embedLeft_glue]
    by_cases h : ν = τ
    · subst τ
      have hb : S ≠ B := by rintro rfl; exact hu ⟨V,rfl⟩
      simp [hb]
    · simp [h]
  · intro U
    dsimp only
    simp [yMatN_embedLeft_glue]


theorem young_central :
    ((Fintype.card (SYT μ.1) : ℂ) / (N.factorial : ℂ)) •
      ∑ σ : Perm (Fin N), conj (charN μ σ) • yMatN μ σ = 1 := by
  ext T U
  rw [Matrix.smul_apply,Matrix.sum_apply]
  have e (σ : Perm (Fin N)) : (conj (charN μ σ) • yMatN μ σ) T U =
      ∑ V, yMatN μ σ T U * conj (yMatN μ σ V V) := by
    simp [charN,trace,Matrix.diag,Finset.mul_sum,mul_comm]
  simp_rw [e]
  rw [sum_comm]
  simp only [yMatN_orthogonality,↓reduceDIte]
  rw [sum_eq_single T]
  · have hn : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
    have hc : (Fintype.card (SYT μ.1) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨T⟩).ne'
    by_cases h : T = U
    · subst U
      simp only [and_self,ite_true,smul_eq_mul,one_apply_eq]
      field_simp
    · simp [one_apply_ne h,Ne.symm h]
  · intro V _ hv
    simp [Ne.symm hv]
  · simp

theorem intertwiner_central (L : W →ₗ[ℂ] (SYT μ.1 → ℂ))
    (h : ∀ π x, L (ρ π x) = yMatN μ π *ᵥ L x) (x : W) :
    L (centralIdem ρ μ x) = L x := by
  simp only [centralIdem,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,h,
    ← smul_mulVec,← sum_mulVec,young_central,one_mulVec]

theorem prefix_unitRow (hr : r ≤ N) (ν : YDiag r) (hn : ν.1 ≤ μ.1)
    (A : SYT μ.1) (T : SYT ν.1) (S : SkewSYT ν.1 μ.1) (ℓ : W →ₗ[ℂ] ℂ) (x : W) :
    ℓ (matrixUnit ρ μ A (glue hn T S) (centralIdem (prefixRep ρ hr) ν x)) =
    ℓ (matrixUnit ρ μ A (glue hn T S) x) := by
  let L : W →ₗ[ℂ] (SYT ν.1 → ℂ) :=
    { toFun := fun y U => unitRow ρ μ A ℓ y (glue hn U S)
      map_add' := by intro y z; funext U; simp
      map_smul' := by intro a y; funext U; simp }
  have he (π : Perm (Fin r)) (y : W) :
      L (prefixRep ρ hr π y) = yMatN ν π *ᵥ L y := by
    funext U
    change unitRow ρ μ A ℓ (ρ (embedLeft hr π) y) (glue hn U S) = _
    rw [unitRow_equivariant,prefix_action]
    rfl
  exact congrFun (intertwiner_central _ _ L he x) T

theorem unitRow_strip (h : r + m = N) (ν : YDiag r) (hn : ν.1 ≤ μ.1)
    (A : SYT μ.1) (T : SYT ν.1) (S : SkewSYT ν.1 μ.1) (ℓ : W →ₗ[ℂ] ℂ) (x : W)
    (hne : ℓ (matrixUnit ρ μ A (glue hn T S) x) ≠ 0)
    (hs : ∀ i hi, ρ (embedRight h (adjSwap i hi)) x = x) : IsHorizStrip ν.1 μ.1 := by
  refine invariant_strip h hn T S (unitRow ρ μ A ℓ x) hne ?_
  intro i hi
  rw [← unitRow_equivariant,hs]

/-- Prefix support in a pure parent type forces a horizontal strip when
the suffix acts trivially. The functional need only see that component. -/
theorem prefix_support_strip (hr : r ≤ N) (h : r + m = N) (ν : YDiag r)
    (x : W) (ℓ : W →ₗ[ℂ] ℂ) (hp : centralIdem ρ μ x = x)
    (hs : ∀ i hi, ρ (embedRight h (adjSwap i hi)) x = x)
    (hne : ℓ (centralIdem (prefixRep ρ hr) ν x) ≠ 0) :
    IsHorizStrip ν.1 μ.1 := by
  let P := centralIdem (prefixRep ρ hr) ν
  have hfix : centralIdem ρ μ (P x) = P x := by
    have e (π : Perm (Fin r)) :
        centralIdem ρ μ (prefixRep ρ hr π x) = prefixRep ρ hr π x := by
      change (centralIdem ρ μ * ρ (embedLeft hr π)) x = _
      rw [centralIdem_comm, mul_apply_eq_comp, hp]
      rfl
    unfold P
    conv_lhs => rhs; unfold centralIdem
    conv_rhs => unfold centralIdem
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, e]
  have hn : ℓ (centralIdem ρ μ (P x)) ≠ 0 := by rw [hfix]; exact hne
  rw [centralIdem_eq_sum_matrixUnit, LinearMap.sum_apply, map_sum] at hn
  obtain ⟨U,_,hu⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨⟨⟨τ,hτ⟩,T,S⟩,rfl⟩ := (branchEquiv hr μ).symm.surjective U
  let A := glue hτ T S
  change ℓ (matrixUnit ρ μ A (glue hτ T S) (P x)) ≠ 0 at hu
  have he : τ = ν := by
    by_contra ht
    rw [← prefix_unitRow ρ μ hr τ hτ A T S ℓ (P x)] at hu
    have hz : centralIdem (prefixRep ρ hr) τ (P x) = 0 := by
      change (centralIdem (prefixRep ρ hr) τ * centralIdem (prefixRep ρ hr) ν) x = _
      rw [centralIdem_mul, ite_eq_right ht]
      rfl
    simp [hz] at hu
  subst τ
  unfold P at hu
  rw [prefix_unitRow] at hu
  exact unitRow_strip ρ μ h ν hτ A T S ℓ x hu hs

end SecantCubic.YoungIdem
