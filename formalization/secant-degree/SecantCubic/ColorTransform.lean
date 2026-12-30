import SecantCubic.SelectedTail

/-!
# The joint Young transform

A single Fourier coefficient specifies one tableau for each color.
Conjugating the kernel makes right translation act by the Young matrix,
rather than by its complex conjugate.
-/
noncomputable section
namespace SecantCubic.Cut
open Finset Equiv Matrix Selection YoungIdem YoungRep YoungOrth YoungPieri SignedModel YD
open scoped Classical

variable {κ : CubicFormat} {p t : ℕ} {ι : Type}

abbrev Labels (κ : CubicFormat) (p : ℕ) := (c : κ.Color) → Perm (Fin (Length p c))
abbrev Basis (κ : CubicFormat) (p : ℕ) := (c : κ.Color) → MatIdx (Length p c)
abbrev Space (κ : CubicFormat) (p : ℕ) (ι : Type) := Labels κ p → ι → ℂ

def kernel (κ : CubicFormat) (p : ℕ) : Matrix (Basis κ p) (Labels κ p) ℂ :=
  fun b σ => ∏ c, star (fourierMat (Length p c) (b c) (σ c))

theorem kernel_unitary (κ : CubicFormat) (p : ℕ) :
    (kernel κ p)ᴴ * kernel κ p = 1 := by
  have he {N : ℕ} (σ τ : Perm (Fin N)) :
      ∑ a, fourierMat N a σ * star (fourierMat N a τ) = if σ = τ then 1 else 0 := by
    have hu : (fourierMat N)ᴴ * fourierMat N = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (card_MatIdx N))).mp
        (fourierMat_mul_conjTranspose N)
    simpa only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply,mul_comm,eq_comm] using
      congrArg (fun M => M τ σ) hu
  ext σ τ
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [conjTranspose_apply,kernel,star_prod,star_star,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun c a =>
    fourierMat (Length p c) a (σ c) * star (fourierMat (Length p c) a (τ c)))]
  simp_rw [he]
  rw [prod_boole]
  simp [funext_iff]

def transform (κ : CubicFormat) (p : ℕ) (ι : Type) :
    Space κ p ι →ₗ[ℂ] (Basis κ p × ι → ℂ) where
  toFun F b := (kernel κ p *ᵥ fun σ => F σ b.2) b.1
  map_add' F G := by
    funext b
    exact congrFun (mulVec_add (kernel κ p) (fun σ => F σ b.2) (fun σ => G σ b.2)) b.1
  map_smul' z F := by
    funext b
    exact congrFun (mulVec_smul (kernel κ p) z (fun σ => F σ b.2)) b.1

def inner [Fintype ι] (F G : Space κ p ι) := ∑ σ, ∑ i, star (F σ i) * G σ i
def massSq [Fintype ι] (F : Space κ p ι) := ∑ σ, ∑ i, ‖F σ i‖ ^ 2

theorem transform_inner [Fintype ι] (F G : Space κ p ι) :
    ∑ b, star (transform κ p ι F b) * transform κ p ι G b = inner F G := by
  rw [Fintype.sum_prod_type,sum_comm,inner,sum_comm (s := (univ : Finset (Labels κ p)))]
  refine sum_congr rfl fun i _ => ?_
  change star (kernel κ p *ᵥ fun σ => F σ i) ⬝ᵥ (kernel κ p *ᵥ fun σ => G σ i) = _
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,kernel_unitary,one_mulVec]
  rfl

theorem transform_mass [Fintype ι] (F : Space κ p ι) :
    ∑ b, ‖transform κ p ι F b‖ ^ 2 = massSq F := by
  have he := congrArg Complex.re (transform_inner F F)
  simpa only [massSq,inner,Complex.re_sum,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq] using he

variable {c : κ.Color}

def shift (c : κ.Color) (π : Perm (Fin (Length p c))) : Labels κ p :=
  Function.update 1 c π

def translate (c : κ.Color) (π : Perm (Fin (Length p c))) (F : Space κ p ι) :
    Space κ p ι := fun σ => F (σ * shift c π)

def changeColumn (b : Basis κ p) (c : κ.Color) (T : SYT (b c).1.1) : Basis κ p :=
  Function.update b c ⟨(b c).1,(b c).2.1,T⟩

@[simp] theorem change_self (b : Basis κ p) (c : κ.Color) :
    changeColumn b c (b c).2.2 = b := by
  unfold changeColumn
  exact Function.update_eq_self c b

theorem kernel_shift (b : Basis κ p) (c : κ.Color) (π : Perm (Fin (Length p c)))
    (σ : Labels κ p) :
    kernel κ p b (σ * (shift c π)⁻¹) =
      ∑ U, yMatN (b c).1 π (b c).2.2 U * kernel κ p (changeColumn b c U) σ := by
  let r := ∏ d ∈ univ.erase c, star (fourierMat (Length p d) (b d) (σ d))
  have split (a : Basis κ p) (τ : Labels κ p) (ha : ∀ d, d ≠ c → a d = b d)
      (hτ : ∀ d, d ≠ c → τ d = σ d) :
      kernel κ p a τ = star (fourierMat (Length p c) (a c) (τ c)) * r := by
    unfold kernel
    rw [← mul_prod_erase _ _ (mem_univ c)]
    congr 1
    exact prod_congr rfl fun d hd => by
      rw [ha d (mem_erase.mp hd).1,hτ d (mem_erase.mp hd).1]
  rw [split b _ (fun _ _ => rfl) (by intro d hd; simp [shift,hd])]
  have ea (U : SYT (b c).1.1) := split (changeColumn b c U) σ
    (fun d hd => Function.update_of_ne hd _ _) (fun _ _ => rfl)
  simp only [ea]
  simp only [changeColumn,Function.update_self]
  simp only [shift,Function.update_self,Pi.mul_apply,Pi.inv_apply,
    fourierMat,yMatN_mul,yMatN_inv,Matrix.mul_apply,conjTranspose_apply,star_mul',
    star_sum,star_star,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun U _ => ?_
  ring

theorem transform_translate (F : Space κ p ι) (b : Basis κ p) (i : ι)
    (c : κ.Color) (π : Perm (Fin (Length p c))) :
    transform κ p ι (translate c π F) (b,i) =
      ∑ U, yMatN (b c).1 π (b c).2.2 U * transform κ p ι F (changeColumn b c U,i) := by
  change ∑ σ, kernel κ p b σ * F (σ * shift c π) i =
    ∑ U, yMatN (b c).1 π (b c).2.2 U * ∑ σ, kernel κ p (changeColumn b c U) σ * F σ i
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (SYT (b c).1.1)))]
  refine Fintype.sum_equiv (Equiv.mulRight (shift c π)) _ _ fun σ => ?_
  simp only [Equiv.coe_mulRight,← mul_assoc,← Finset.sum_mul,← kernel_shift,
    mul_inv_cancel_right]


theorem transform_star (F : Space κ p ι) (b : Basis κ p) (i : ι)
    (c : κ.Color) (k : Fin (Length p c)) :
    transform κ p ι (∑ a ∈ earlier k, translate c (swap a k) F) (b,i) =
      (boxContent k (b c) : ℂ) * transform κ p ι F (b,i) := by
  rw [map_sum,Finset.sum_apply]
  simp_rw [transform_translate]
  rw [sum_comm]
  simp only [← Finset.sum_mul,earlier,← Matrix.sum_apply,prefix_star_diagonal,
    Matrix.diagonal_apply]
  rw [sum_eq_single (b c).2.2]
  · simp [boxContent]
  · intro U _ hU
    simp [Ne.symm hU]
  · simp

/-- The embedding need only intertwine independent strand permutations.
No assumption on the spectral support of its image is required. -/
structure Model (κ : CubicFormat) (p : ℕ) (D : κ.Color → ℕ) (ι : Type) where
  map : CubicForm κ D (Fin p) →ₗ[ℂ] Space κ p ι
  equivariant : ∀ c π f,
    map (strandRep (Selection.slotOrder p c) D π f) = translate c π (map f)

variable {D : κ.Color → ℕ} (M : Model κ p D ι) (b : Basis κ p) (i : ι)

def Model.row (c : κ.Color) : CubicForm κ D (Fin p) →ₗ[ℂ] (SYT (b c).1.1 → ℂ) where
  toFun f U := transform κ p ι (M.map f) (changeColumn b c U,i)
  map_add' f g := by funext U; simp
  map_smul' z f := by funext U; simp

theorem Model.row_action (c : κ.Color) (π : Perm (Fin (Length p c)))
    (f : CubicForm κ D (Fin p)) :
    M.row b i c (strandRep (Selection.slotOrder p c) D π f) =
      yMatN (b c).1 π *ᵥ M.row b i c f := by
  funext U
  change transform _ _ _ (M.map _) (changeColumn b c U,i) = _
  rw [M.equivariant,transform_translate]
  unfold changeColumn
  rw [Function.update_self]
  simp only [changeColumn, Function.update_idem, Matrix.mulVec,
    dotProduct,Model.row,LinearMap.coe_mk,AddHom.coe_mk]

theorem Model.central (c : κ.Color) (f : CubicForm κ D (Fin p)) :
    transform κ p ι (M.map (centralIdem (strandRep (Selection.slotOrder p c) D) (b c).1 f))
      (b,i) = transform κ p ι (M.map f) (b,i) := by
  have he := congrFun (intertwiner_central _ _ (M.row b i c) (M.row_action b i c) f) (b c).2.2
  simpa only [Model.row, LinearMap.coe_mk, AddHom.coe_mk, change_self] using he

def branchShape (h : t ≤ p) (b : Basis κ p) (c : κ.Color) : YDiag (Length t c) :=
  ((branchEquiv (length_le h c) (b c).1 (b c).2.2).1).1

theorem Model.prefix (h : t ≤ p) (c : κ.Color) (f : CubicForm κ D (Fin p)) :
    transform κ p ι (M.map (centralIdem
      (prefixRep (strandRep (Selection.slotOrder p c) D) (length_le h c))
        (branchShape h b c) f)) (b,i) = transform κ p ι (M.map f) (b,i) := by
  let ρ := strandRep (Selection.slotOrder p c) D
  let e := branchEquiv (length_le h c) (b c).1
  obtain ⟨⟨ν,T,S⟩,he⟩ := e.symm.surjective (b c).2.2
  have hn : branchShape h b c = ν.1 := by
    change (e _).1.1 = _
    rw [← he,Equiv.apply_symm_apply]
  let L : CubicForm κ D (Fin p) →ₗ[ℂ] (SYT ν.1.1 → ℂ) :=
    { toFun := fun x U => M.row b i c x (glue ν.2 U S)
      map_add' := by intro x y; funext U; simp
      map_smul' := by intro a x; funext U; simp }
  have ha (π : Perm (Fin (Length t c))) (x : CubicForm κ D (Fin p)) :
      L (prefixRep ρ (length_le h c) π x) = yMatN ν.1 π *ᵥ L x := by
    funext U
    change M.row b i c (ρ (embedLeft _ π) x) (glue ν.2 U S) = _
    unfold ρ
    rw [M.row_action,prefix_action]
    rfl
  have heq := congrFun (intertwiner_central _ _ L ha f) T
  change glue ν.2 T S = (b c).2.2 at he
  rw [hn]
  simpa only [L, Model.row, LinearMap.coe_mk, AddHom.coe_mk, he, change_self, ρ] using heq

theorem Model.joint (h : t ≤ p) (L : List κ.Color) (f : CubicForm κ D (Fin p))
    (hn : transform κ p ι (M.map f) (b,i) ≠ 0) :
    restrictTypes h (branchShape h b) D L f ≠ 0 := by
  have he : transform κ p ι (M.map (restrictTypes h (branchShape h b) D L f)) (b,i) =
      transform κ p ι (M.map f) (b,i) := by
    induction L with
    | nil => rfl
    | cons c l ih => rw [restrictTypes,mul_apply_eq_comp,M.prefix,ih]
  intro hz
  exact hn (by rw [← he,hz,map_zero,map_zero]; rfl)

end SecantCubic.Cut
