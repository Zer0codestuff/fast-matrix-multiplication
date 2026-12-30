import SecantCubic.ModelSymmetry

/-!
# Normalized signed realization of a selected state

Each color slice is a signed bundle up to a permutation of spectators.
This retains the residual representation even for repeated colors.
-/
noncomputable section
namespace SecantCubic.Cut
open Finset Equiv Matrix Selection YoungOrth SignedModel YD
open scoped Classical

variable {κ : CubicFormat} {p h : ℕ} {μ : Shapes κ p} {D : κ.Color → ℕ}

theorem unit_packet (u : CubicState κ) (hu : u.Selected) :
    ∃ J : Packet u.diagram (fun c => u.n (c,0)), star (J.map u.f) ⬝ᵥ J.map u.f = 1 := by
  obtain ⟨J,hJ⟩ := exists_packet u hu
  let s := ∑ T, ‖J.map u.f T‖^2
  have hp : 0 < s := by
    obtain ⟨T,hT⟩ := Function.ne_iff.mp hJ
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨T,mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hT)⟩
  let z : ℂ := (Real.sqrt s : ℂ)⁻¹
  let K : Packet u.diagram (fun c => u.n (c,0)) :=
    { map := z • J.map
      equivariant := by
        intro c π f T
        simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,J.equivariant,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  have he : star (J.map u.f) ⬝ᵥ J.map u.f = (s : ℂ) := by
    simp [dotProduct,s,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  refine ⟨K,?_⟩
  simp only [K,LinearMap.smul_apply,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,he]
  have hh : (Real.sqrt s : ℂ)^2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt hp.le
  have hn : (Real.sqrt s : ℂ) ≠ 0 := by positivity
  simp only [z,Complex.star_def,map_inv₀,Complex.conj_ofReal]
  field_simp
  exact hh.symm

structure Realization (u : CubicState κ) (h : ℕ) where
  J : Packet u.diagram (fun c => u.n (c,0))
  P : Frames u.diagram h
  unit : star (J.map u.f) ⬝ᵥ J.map u.f = 1

theorem realization (u : CubicState κ) (hu : u.Selected) (h : ℕ) : Nonempty (Realization u h) := by
  obtain ⟨J,hJ⟩ := unit_packet u hu
  exact ⟨⟨J,fun c => Classical.choice (signedFrame_of_chain (chain (u.diagram c) h (2*h) le_rfl)),hJ⟩⟩

namespace Realization

variable {u : CubicState κ} (A : Realization u h)

def model := A.J.model A.P
def state := A.model.map u.f

theorem normalized : massSq A.state = 1 := by
  have he : inner A.state A.state = 1 := (embed_inner A.P (A.J.map u.f) (A.J.map u.f)).trans A.unit
  simpa only [inner,Complex.re_sum,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq,Complex.one_re,massSq] using congrArg Complex.re he

theorem projected (S : Finset (Fin u.p)) : massSq (A.model.map (cubicProject S u.f)) ≤ 1 :=
  (A.model.project_bound u.f S).trans_eq A.normalized

end Realization

abbrev Aux (μ : Shapes κ p) (h : ℕ) (c : κ.Color) :=
  Rest p c × ((d : {d : κ.Color // d ≠ c}) → Residue μ h d.val)

def regroup (μ : Shapes κ p) (h : ℕ) (c : κ.Color) :
    Aux μ h c × Residue μ h c ≃ Rest p c × Spectators μ h :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodComm _ _).trans (piSplitAt c (Residue μ h)).symm))

def bundleInput (P : Frames μ h) (x : Tabs μ → ℂ) (c : κ.Color) (j : Aux μ h c) :=
  contract P x c j.1 ((piSplitAt c (Residue μ h)).symm (rowMajorSYT _,j.2))

theorem regroup_slice (P : Frames μ h) (x : Tabs μ → ℂ) (c : κ.Color)
    (π : Perm (Fin (Length p c))) (j : Aux μ h c × Residue μ h c) :
    slice c (embed P x) π (regroup μ h c j) = (P c).bundle (bundleInput P x c) π j := by
  let e := (piSplitAt c (Residue μ h)).symm
  change slice c (embed P x) π (j.1.1,e (j.2,j.1.2)) = _
  rw [slice_embed]
  have hc : e (j.2,j.1.2) c = j.2 := by simp [e,piSplitAt_symm_apply]
  have he : contract P x c j.1.1 (e (j.2,j.1.2)) = bundleInput P x c j.1 := by
    funext T
    refine sum_congr rfl fun s _ => ?_
    congr 1
    exact prod_congr rfl fun d _ => by simp [e,piSplitAt_symm_apply,d.property]
  rw [hc,he]
  rfl

variable {N : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem reindex_transitive (e : J ≃ I) {F : Fibres N I} {G : Fibres N J}
    (he : ∀ σ j, F σ (e j) = G σ j) (t : Fin N) (ht : TransitiveAt F t) :
    TransitiveAt G t := by
  intro a
  obtain ⟨π,U,hπ,hu,hf⟩ := ht a
  let V : (J → ℂ) →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun x => U (x ∘ e.symm) ∘ e
      map_add' := by intro x y; rw [show (x+y) ∘ e.symm = x ∘ e.symm + y ∘ e.symm from rfl,map_add]; rfl
      map_smul' := by intro z x; rw [show (z • x) ∘ e.symm = z • (x ∘ e.symm) from rfl,map_smul]; rfl }
  refine ⟨π,V,hπ,fun x => ?_,fun σ => ?_⟩
  · refine Eq.trans (b := star (U (x ∘ e.symm)) ⬝ᵥ U (x ∘ e.symm))
      (Fintype.sum_equiv e _ _ fun _ => rfl) ?_
    rw [hu]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  · have h : G σ ∘ e.symm = F σ := by funext i; simp [← he]
    funext j
    change G (σ * π) j = U (G σ ∘ e.symm) (e j)
    rw [← he,h,hf]

theorem reindex_error (e : J ≃ I) {F : Fibres N I} {G : Fibres N J}
    (he : ∀ σ j, F σ (e j) = G σ j) (R : Finset (Fin N)) (t : Fin N) (a : ℝ) :
    energy (starAction t (testLetter R t F) - (a : ℂ) • testLetter R t F) =
      energy (starAction t (testLetter R t G) - (a : ℂ) • testLetter R t G) := by
  have hx (σ j) : testLetter R t F σ (e j) = testLetter R t G σ j := by
    unfold testLetter; split <;> simp [he]
  rw [energy_sq,energy_sq]
  refine sum_congr rfl fun σ _ => ?_
  symm
  exact Fintype.sum_equiv e _ _ fun j => by
    simp only [Pi.sub_apply,Pi.smul_apply,starAction,Finset.sum_apply,hx]


def center {N : ℕ} (ν : YDiag N) (h : ℕ) : StepClass (2*h) → ℝ
  | none => 0
  | some l => (if l.val < h then -1 else 1) * (((block ν h l.val).card : ℝ) - 1)

def errorCap (p h : ℕ) : ℝ :=
  (3 * (p : ℝ) / (h + 1))^2 + (2 * h + 1) * (2 * (3 * p))

theorem pairing_one {F : Fibres N I} (hr : energy F = 1) : pairing F F = 1 := by
  have hi : star (pairing F F) = pairing F F := by simp [pairing,dotProduct,mul_comm]
  have him := congrArg Complex.im hi
  simp only [Complex.star_def,Complex.conj_im] at him
  exact Complex.ext hr (by simp; linarith)

theorem bundle_error {N : ℕ} {ν : YDiag N} (hn : N ≤ 3 * p)
    (P : SignedFrame ν h (2*h) (stage ν.1 h (2*h)))
    (x : I → SYT ν.1 → ℂ) (t : Fin N) (l : StepClass (2*h))
    (hu : pairing (P.bundle x) (P.bundle x) = 1) (ht : TransitiveAt (P.bundle x) t) :
    let V := testLetter (labels ν h l) t (P.bundle x)
    energy (starAction t V - (center ν h l : ℂ) • V) ≤ errorCap p h := by
  have hn' : (N : ℝ) ≤ 3 * p := by exact_mod_cast hn
  unfold errorCap
  cases l with
  | none =>
    simp only [center,Complex.ofReal_zero,zero_smul,sub_zero]
    refine (P.residual_bound x t rfl hu ht).trans ?_
    have hw : max (height (stage ν.1 h (2*h)).1 : ℝ) (width (stage ν.1 h (2*h)).1 : ℝ)
        ≤ 3 * p / ((h : ℝ) + 1) := by
      apply (le_div_iff₀ (by positivity : 0 < (h : ℝ) + 1)).mpr
      have hh := max_le (peelRes_height_le ν.1 h) (peelRes_width_le ν.1 h)
      rw [ν.2,Nat.le_div_iff_mul_le (by omega)] at hh
      exact_mod_cast (hh.trans hn)
    exact add_le_add (pow_le_pow_left₀ (by positivity) hw 2)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  | some l =>
    have hc : (center ν h (some l) : ℂ) =
        eps h l.val * (((block ν h l.val).card : ℂ) - 1) := by
      by_cases hl : l.val < h <;> simp [center,eps,hl]
    simp only [hc]
    have H := P.bundle_laws x
    refine (H.error_bound hu l t (fun j => by rw [H.error_eq,H.error_eq,ht.outgoing_eq])).trans ?_
    refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
    have hcard : ((block ν h l.val).card : ℝ) ≤ 3 * p := by
      exact_mod_cast ((card_le_univ _).trans ((Fintype.card_fin N).le.trans hn))
    gcongr

abbrev Assignment (κ : CubicFormat) (p h : ℕ) :=
  (c : κ.Color) → Fin (Length p c) → StepClass (2*h)

def rules (μ : Shapes κ p) (R : Assignment κ p h) : Rules κ p :=
  fun c k => labels (μ c) h (R c k)

def target {t : ℕ} (μ : Shapes κ p) (R : Assignment κ p h) (k : Head κ p t) :=
  center (μ k.1) h (R k.1 k.2.val)

namespace Realization
variable {u : CubicState κ} (A : Realization u h)

theorem letter_bound {t : ℕ} (R : Assignment κ u.p h) (k : Head κ u.p t) :
    letterError (rules u.diagram R) k A.state (target u.diagram R k) ≤ errorCap u.p h := by
  let c := k.1
  let e := regroup u.diagram h c
  let x := bundleInput A.P (A.J.map u.f) c
  let G := (A.P c).bundle x
  have he (σ j) : slice c A.state σ (e j) = G σ j :=
    regroup_slice A.P (A.J.map u.f) c σ j
  have hn : pairing G G = 1 := by
    have hr : energy G = massSq A.state := by
      rw [← slice_mass c,energy_sq,energy_sq]
      exact sum_congr rfl fun _ _ => Fintype.sum_equiv e _ _ fun j => by rw [he]
    rw [A.normalized] at hr
    exact pairing_one hr
  have ht := reindex_transitive e he k.2.val (A.model.transitive u.inv c k.2.val)
  refine (reindex_error e he _ k.2.val _).trans_le ?_
  exact bundle_error (Nat.mul_le_mul_right u.p (CubicState.mult_le_three c))
    (A.P c) x k.2.val (R c k.2.val) hn ht

end Realization

end SecantCubic.Cut
