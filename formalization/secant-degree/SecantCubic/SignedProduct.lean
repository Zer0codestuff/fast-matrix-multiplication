import SecantCubic.YoungPacket

/-!
# Tensor product of signed frames

The output keeps the residual tableau of each color. Holding the other
coordinates fixed recovers a one-color orbit with a contracted input.
-/
noncomputable section
namespace SecantCubic.Cut
open Finset Equiv Matrix Selection YoungRep YoungOrth SignedModel YD
open scoped Classical

variable {κ : CubicFormat} {p h : ℕ} {μ : Shapes κ p}

abbrev Residue (μ : Shapes κ p) (h : ℕ) (c : κ.Color) :=
  SYT (stage (μ c).1 h (2*h)).1

abbrev Spectators (μ : Shapes κ p) (h : ℕ) := (c : κ.Color) → Residue μ h c

abbrev Frames (μ : Shapes κ p) (h : ℕ) := (c : κ.Color) →
  SignedFrame (μ c) h (2*h) (stage (μ c).1 h (2*h))

variable (P : Frames μ h)

def factor (c : κ.Color) (π : Perm (Fin (Length p c))) :=
  (P c).B * yMatN (μ c) π

def jointMatrix : Matrix (Labels κ p × Spectators μ h) (Tabs μ) ℂ :=
  fun q T => ∏ c, factor P c (q.1 c) (q.2 c) (T c)

theorem factor_gram (c : κ.Color) (A B : SYT (μ c).1) :
    ∑ π, ∑ i, star (factor P c π i A) * factor P c π i B = if A = B then 1 else 0 := by
  have e := congrArg (fun M => M A B) (P c).gram
  simpa only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply,factor] using e

theorem joint_gram : (jointMatrix P)ᴴ * jointMatrix P = 1 := by
  ext T U
  rw [Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type]
  simp only [conjTranspose_apply,jointMatrix,star_prod,← Finset.prod_mul_distrib]
  have he (σ : Labels κ p) :
      (∑ i : Spectators μ h, ∏ c, star (factor P c (σ c) (i c) (T c)) *
        factor P c (σ c) (i c) (U c)) =
      ∏ c, ∑ i, star (factor P c (σ c) i (T c)) * factor P c (σ c) i (U c) :=
    (Fintype.prod_sum (fun c i =>
      star (factor P c (σ c) i (T c)) * factor P c (σ c) i (U c))).symm
  simp_rw [he]
  rw [← Fintype.prod_sum (fun c π =>
    ∑ i, star (factor P c π i (T c)) * factor P c π i (U c))]
  simp_rw [factor_gram]
  rw [prod_boole]
  simp [funext_iff]

def embed : (Tabs μ → ℂ) →ₗ[ℂ] Space κ p (Spectators μ h) where
  toFun x σ i := (jointMatrix P *ᵥ x) (σ,i)
  map_add' x y := by funext σ i; exact congrFun (mulVec_add _ _ _) (σ,i)
  map_smul' z x := by funext σ i; exact congrFun (mulVec_smul _ _ _) (σ,i)

theorem embed_inner (x y : Tabs μ → ℂ) :
    inner (embed P x) (embed P y) = star x ⬝ᵥ y := by
  have he : star (jointMatrix P *ᵥ x) ⬝ᵥ (jointMatrix P *ᵥ y) = star x ⬝ᵥ y := by
    rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,joint_gram,one_mulVec]
  rw [dotProduct,Fintype.sum_prod_type] at he
  exact he

abbrev Others (μ : Shapes κ p) (c : κ.Color) :=
  (d : {d : κ.Color // d ≠ c}) → SYT (μ d.val).1

def joinTabs (c : κ.Color) (T : SYT (μ c).1) (s : Others μ c) : Tabs μ :=
  (piSplitAt c (fun d => SYT (μ d).1)).symm (T,s)

@[simp] theorem join_self (c : κ.Color) (T : SYT (μ c).1) (s : Others μ c) :
    joinTabs c T s c = T := by simp [joinTabs,piSplitAt_symm_apply]

theorem join_update (c : κ.Color) (T U : SYT (μ c).1) (s : Others μ c) :
    Function.update (joinTabs c T s) c U = joinTabs c U s := by
  funext d
  by_cases hd : d = c
  · subst d; simp
  · simp [joinTabs,piSplitAt_symm_apply,hd]

def outsideFactor (c : κ.Color) (τ : Rest p c) (i : Spectators μ h) (s : Others μ c) :=
  ∏ d : {d : κ.Color // d ≠ c}, factor P d.val (τ d) (i d.val) (s d)

def contract (x : Tabs μ → ℂ) (c : κ.Color) (τ : Rest p c)
    (i : Spectators μ h) (T : SYT (μ c).1) :=
  ∑ s : Others μ c, outsideFactor P c τ i s * x (joinTabs c T s)

theorem split_matrix (c : κ.Color) (π : Perm (Fin (Length p c))) (τ : Rest p c)
    (i : Spectators μ h) (T : SYT (μ c).1) (s : Others μ c) :
    jointMatrix P ((split p c).symm (π,τ),i) (joinTabs c T s) =
      factor P c π (i c) T * outsideFactor P c τ i s := by
  unfold jointMatrix outsideFactor
  rw [← mul_prod_erase _ _ (mem_univ c),join_self]
  have he : (split p c).symm (π,τ) c = π := by simp [split,piSplitAt_symm_apply]
  simp only [he]
  congr 1
  symm
  refine prod_bij (fun d _ => d.val) (fun d _ => mem_erase.mpr ⟨d.property,mem_univ _⟩)
    (fun _ _ _ _ heq => Subtype.ext heq)
    (fun d hd => ⟨⟨d,(mem_erase.mp hd).1⟩,mem_univ _,rfl⟩) ?_
  intro d _
  simp [joinTabs,split,piSplitAt_symm_apply,d.property]

theorem slice_embed (x : Tabs μ → ℂ) (c : κ.Color) (π : Perm (Fin (Length p c)))
    (τ : Rest p c) (i : Spectators μ h) :
    slice c (embed P x) π (τ,i) = orbit (μ c) (P c).B (contract P x c τ i) π (i c) := by
  change ∑ T, jointMatrix P ((split p c).symm (π,τ),i) T * x T = _
  rw [← Equiv.sum_comp (piSplitAt c (fun d => SYT (μ d).1)).symm,Fintype.sum_prod_type]
  change ∑ T, ∑ s, jointMatrix P ((split p c).symm (π,τ),i) (joinTabs c T s) *
    x (joinTabs c T s) = ∑ T, factor P c π (i c) T * contract P x c τ i T
  simp only [split_matrix,contract,Finset.mul_sum,mul_assoc]

variable {D : κ.Color → ℕ}

theorem Packet.contract_action (J : Packet μ D) (f : CubicForm κ D (Fin p))
    (c : κ.Color) (π : Perm (Fin (Length p c))) (τ : Rest p c) (i : Spectators μ h) :
    contract P (J.map (strandRep (Selection.slotOrder p c) D π f)) c τ i =
      yMatN (μ c) π *ᵥ contract P (J.map f) c τ i := by
  funext T
  simp only [contract,J.equivariant,join_self,join_update,Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def Packet.model (J : Packet μ D) : Model κ p D (Spectators μ h) where
  map := (embed P).comp J.map
  equivariant := by
    intro c π f
    funext σ i
    obtain ⟨⟨a,τ⟩,rfl⟩ := (split p c).symm.surjective σ
    change slice c (embed P (J.map _)) a (τ,i) =
      slice c (translate c π (embed P (J.map f))) a (τ,i)
    rw [slice_translate,slice_embed,slice_embed,Packet.contract_action,orbit_equivariant]

end SecantCubic.Cut
