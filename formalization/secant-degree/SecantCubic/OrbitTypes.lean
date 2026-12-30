import SecantCubic.WeightOrder

/-!
# Detecting types on one orbit

The Fourier coefficient of a word is an intertwiner in the input tensor.
Its adjoint has range fixed by the stabilizer of the word. Re-embedding a
nonzero column on the row orbit realizes the score of its diagram.
-/
noncomputable section
namespace SecantCubic.WordType
open Finset Equiv Matrix YD YoungIdem YoungOrth YoungRep
open scoped Classical ComplexConjugate

variable {N d : ℕ}

abbrev Tensor (N d : ℕ) := (Fin N → Fin d) → ℂ

def packet (μ : YDiag N) (w : Fin N → Fin d) :
    Tensor N d →ₗ[ℂ] Matrix (SYT μ.1) (SYT μ.1) ℂ where
  toFun f := ∑ σ : Perm (Fin N), f (w ∘ σ) • yMatN μ σ⁻¹
  map_add' f g := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' z f := by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

theorem packet_tensor (μ : YDiag N) (w : Fin N → Fin d) (f : Tensor N d) (π : Perm (Fin N)) :
    packet μ w (tensorRep N d π f) = yMatN μ π * packet μ w f := by
  simp only [packet,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ => ?_
  change f ((w ∘ σ) ∘ π) • yMatN μ σ⁻¹ =
    yMatN μ π * (f (w ∘ ⇑(σ * π)) • yMatN μ (σ * π)⁻¹)
  rw [Matrix.mul_smul,← yMatN_mul,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
  rfl

theorem packet_word (μ : YDiag N) (w : Fin N → Fin d) (f : Tensor N d) (π : Perm (Fin N)) :
    packet μ (w ∘ π) f = packet μ w f * yMatN μ π := by
  simp only [packet,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
  change f ((w ∘ π) ∘ σ) • yMatN μ σ⁻¹ =
    (f (w ∘ ⇑(π * σ)) • yMatN μ (π * σ)⁻¹) * yMatN μ π
  rw [Matrix.smul_mul,← yMatN_mul,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  rfl

theorem packet_trace (μ : YDiag N) (w : Fin N → Fin d) (f : Tensor N d) :
    centralIdem (tensorRep N d) μ f w =
      ((Fintype.card (SYT μ.1) : ℂ) / (N.factorial : ℂ)) * (packet μ w f).trace := by
  simp only [centralIdem,LinearMap.smul_apply,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,packet,LinearMap.coe_mk,AddHom.coe_mk,trace_sum,trace_smul,charN_conj]
  congr 1
  exact sum_congr rfl fun σ _ => mul_comm _ _

theorem packet_stabilizer (μ : YDiag N) (w : Fin N → Fin d) (f : Tensor N d)
    (hp : packet μ w f ≠ 0) :
    ∃ x : SYT μ.1 → ℂ, x ≠ 0 ∧ ∀ a b, w a = w b → yMatN μ (swap a b) *ᵥ x = x := by
  obtain ⟨i,j,hij⟩ : ∃ i j, packet μ w f i j ≠ 0 := by
    by_contra! h
    exact hp (Matrix.ext h)
  refine ⟨(packet μ w f)ᴴ.col i,fun e => hij ?_,?_⟩
  · have := congrFun e j
    simpa using this
  intro a b hab
  have he : w ∘ ⇑(swap a b) = w := by
    funext u
    by_cases ha : u = a
    · simp [ha,hab]
    by_cases hb : u = b
    · simp [hb,hab]
    simp [swap_apply_of_ne_of_ne ha hb]
  have h := packet_word μ w f (swap a b)
  rw [he] at h
  have e := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,← yMatN_inv] at e
  rw [← col_mul_eq_mulVec_col]
  exact congrArg (fun M => M.col i) e.symm


theorem packet_orbit (μ : YDiag N) (w : Fin N → Fin d) (f : Tensor N d)
    (hp : packet μ w f ≠ 0) : ∃ σ : Perm (Fin N), f (w ∘ σ) ≠ 0 := by
  by_contra! h
  exact hp (by simp [packet,h])

/-- An orbit coefficient detects the diagram and gives an explicit transport
to the extremal row weight. This also handles an empty diagram. -/
theorem move_to_rows (μ : YDiag N) (w : Fin N → Fin d) (f : Tensor N d)
    (hp : packet μ w f ≠ 0) {e : ℕ} (he : height μ.1 ≤ e) :
    ∃ (M : Tensor N d →ₗ[ℂ] Tensor N e) (u : Fin N → Fin e),
      (∀ π g, M (tensorRep N d π g) = tensorRep N e π (M g)) ∧
      M f u ≠ 0 ∧ cols u = μ.1.colLen := by
  obtain ⟨i,j,hij⟩ : ∃ i j, packet μ w f i j ≠ 0 := by
    by_contra! h
    exact hp (Matrix.ext h)
  let L : Tensor N d →ₗ[ℂ] (SYT μ.1 → ℂ) :=
    { toFun := fun g => (packet μ w g).col j
      map_add' := by intro x y; rw [map_add]; rfl
      map_smul' := by intro z x; rw [map_smul]; rfl }
  obtain ⟨Φ,hi,heq,hr⟩ := exists_embed_on_rows μ he
  have hn : Φ (L f) ≠ 0 := by
    intro hz
    rw [← map_zero Φ] at hz
    exact hij (congrFun (hi hz) i)
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hn
  refine ⟨Φ.comp L,u,?_,hu,?_⟩
  · intro π g
    simp only [LinearMap.comp_apply,← heq,L,LinearMap.coe_mk,AddHom.coe_mk,
      packet_tensor,col_mul_eq_mulVec_col]
  · obtain ⟨σ,rfl⟩ := hr _ _ hu
    rw [cols_comp,row_cols]

theorem packet_shape (μ : YDiag N) (w : Fin N → Fin d) (f : Tensor N d)
    (hp : packet μ w f ≠ 0)
    (hmax : ∀ (M : Tensor N d →ₗ[ℂ] Tensor N d), (∀ π g, M (tensorRep N d π g) =
      tensorRep N d π (M g)) → ∀ u, M f u ≠ 0 → points N (cols u) ≤ points N (cols w)) :
    μ.1.colLen = cols w := by
  obtain ⟨x,hx,hs⟩ := packet_stabilizer μ w f hp
  obtain ⟨M,u,he,hu,heq⟩ := move_to_rows μ w f hp (height_le μ w x hx hs)
  apply shape_of_points μ w x hx hs
  rw [← heq]
  exact hmax M he u hu

end SecantCubic.WordType
