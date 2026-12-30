import SecantCubic.CountTransfer
import SecantThreshold.Auxiliary

/-!
# Color-compatible truncation of the local moments

The singles corner has a canonical positive square root. Its columns
stay in their color banks, so they can be attached to distinct auxiliary
vertices without violating the multiplicities of the cubic format.
-/
noncomputable section
namespace SecantCubic.Cut
open Matrix Finset Sum Filter Topology SecantThreshold
open scoped Classical ComplexOrder MatrixOrder

variable {κ : CubicFormat} {α : CubicLetter κ → ℝ}

abbrev Index (κ : CubicFormat) (L : ℕ) := ↥(cubicHeadSet κ L)

/-- Equation (11), before adding auxiliary coordinates. -/
structure Moments (α : CubicLetter κ → ℝ) where
  X : CubicLetter κ → Matrix (CubicLetter κ) (CubicLetter κ) ℂ
  B : Matrix (CubicLetter κ) (CubicLetter κ) ℂ
  skew : ∀ e, (X e)ᵀ = -X e
  colors : ∀ e i j, X e i j ≠ 0 → ColorTriple κ e.1 i.1 j.1
  positive : ∀ L, (B.submatrix (fun i : Index κ L => i.val) Subtype.val).PosSemidef
  bank : ∀ i j, i.1 ≠ j.1 → B i j = 0
  marginal : ∀ i j, Tendsto (fun L => (∑ e ∈ cubicHeadSet κ L, ∑ k ∈ cubicHeadSet κ L,
    X e i k * star (X e j k)) + B i j) atTop (𝓝 (if i = j then (α i : ℂ) else 0))

theorem partners (κ : CubicFormat) (c : κ.Color) : ∃ d a, ColorTriple κ d c a := by
  cases κ <;> fin_cases c <;> decide

def generator (c : κ.Color) : κ.Color := (partners κ c).choose
def auxiliary (c : κ.Color) : κ.Color := (partners κ c).choose_spec.choose

theorem together (c : κ.Color) : ColorTriple κ (generator c) c (auxiliary c) :=
  (partners κ c).choose_spec.choose_spec

namespace Moments
variable (R : Moments α)

def cornerB (L : ℕ) : Matrix (Index κ L) (Index κ L) ℂ :=
  R.B.submatrix Subtype.val Subtype.val

def root (L : ℕ) := CFC.sqrt (R.cornerB L)

theorem selfadj (L : ℕ) : (R.root L)ᴴ = R.root L :=
  (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq

theorem factor (L : ℕ) : R.root L * (R.root L)ᴴ = R.cornerB L := by
  rw [R.selfadj]
  exact CFC.sqrt_mul_sqrt_self _ (R.positive L).nonneg

theorem root_bank (L : ℕ) (i j : Index κ L) (hne : i.val.1 ≠ j.val.1) :
    R.root L i j = 0 := by
  let D : Matrix (Index κ L) (Index κ L) ℂ :=
    diagonal (fun k => if k.val.1 = i.val.1 then 1 else 0)
  have he : Commute (R.cornerB L) D := by
    show R.cornerB L * D = D * R.cornerB L
    ext a b
    simp only [D,Matrix.mul_diagonal,Matrix.diagonal_mul,cornerB,submatrix_apply]
    by_cases h : a.val.1 = b.val.1
    · rw [h,mul_comm]
    · simp [R.bank a b h]
  have hc : Commute (R.root L) D := by
    rw [root,CFC.sqrt_eq_cfc]
    exact he.cfc_nnreal _
  have h := congrArg (fun M => M i j) hc.eq
  simpa [D,Ne.symm hne] using h.symm

def slices (L : ℕ) (e : Index κ L) : Matrix (Index κ L) (Index κ L) ℂ :=
  (R.X e).submatrix Subtype.val Subtype.val

abbrev cutoff (L : ℕ) : CubicCutoffPencil κ L where
  Aux := Index κ L
  E := Index κ L ⊕ Index κ L
  auxColor j := auxiliary j.val.1
  genColor := Sum.elim (fun e => e.val.1) (fun j => generator j.val.1)
  S := extended (R.slices L) (R.root L)
  skew := extended_skew _ _ (by
    intro e
    ext i j
    exact congrArg (fun M => M i.val j.val) (R.skew e))
  supported := by
    rintro (e|e) (i|i) (j|j) hn <;> simp [extended,slices] at hn ⊢
    · exact R.colors e i j hn
    · obtain ⟨rfl,h⟩ := hn
      have he : i.val.1 = j.val.1 := by_contra fun hne => h (R.root_bank L i j hne)
      rw [he]
      exact together _
    · obtain ⟨rfl,h⟩ := hn
      have he : j.val.1 = i.val.1 := by_contra fun hne => h (R.root_bank L j i hne)
      rw [he]
      intro c
      rw [add_comm (if c = auxiliary _ then 1 else 0)]
      exact together _ c

def corner (H L : ℕ) : Matrix (Index κ H) (Index κ H) ℂ :=
  (∑ e ∈ cubicHeadSet κ L, ∑ k ∈ cubicHeadSet κ L,
    let v := fun i : Index κ H => R.X e i k
    vecMulVec v (star v)) + R.cornerB H

theorem corner_limit (H : ℕ) :
    Tendsto (R.corner H) atTop (𝓝 (diagonal (fun i : Index κ H => (α i : ℂ)))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa [vecMulVec_apply,corner,cornerB,diagonal_apply,Matrix.sum_apply] using R.marginal i j

theorem corner_eq (L : ℕ) : ordinary (R.slices L) (R.root L) = R.corner L L := by
  rw [ordinary,R.factor]
  congr 1
  ext i j
  simp only [density,slices,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    submatrix_apply,vecMulVec_apply,Pi.star_apply]
  rw [← sum_attach (cubicHeadSet κ L)]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_attach (cubicHeadSet κ L)]
  rfl

theorem cap (L : ℕ) (m : ℝ) (hm : ∀ i, α i ≤ m) :
    density (R.cutoff L).S ≤ (m : ℂ) • (1 : Matrix (Index κ L ⊕ Index κ L) (Index κ L ⊕ Index κ L) ℂ) := by
  apply extended_cap _ _ m (R.selfadj L)
  rw [R.corner_eq]
  refine le_trans (ge_of_tendsto (R.corner_limit L) ?_) ?_
  · filter_upwards [eventually_ge_atTop L] with n hn
    unfold corner
    apply add_le_add_left
    have pos (e k : CubicLetter κ) := (posSemidef_vecMulVec_self_star
      (fun i : Index κ L => R.X e i k)).nonneg
    exact (sum_le_sum (s := cubicHeadSet κ L) fun e _ =>
      sum_le_sum_of_subset_of_nonneg (cubicHead_mono hn) fun k _ _ => pos e k).trans
      (sum_le_sum_of_subset_of_nonneg (cubicHead_mono hn) fun e _ _ =>
        sum_nonneg fun k _ => pos e k)
  · rw [Matrix.le_iff]
    have eq : (m : ℂ) • (1 : Matrix (Index κ L) (Index κ L) ℂ) -
        diagonal (fun i : Index κ L => (α i : ℂ)) =
        diagonal (fun i : Index κ L => (m : ℂ) - α i) := by
      ext i j
      simp [Matrix.one_apply,diagonal_apply]
      split <;> simp
    rw [eq]
    exact PosSemidef.diagonal (fun i => sub_nonneg.mpr (by simpa using hm i))


theorem diag_limit (i : CubicLetter κ) :
    Tendsto (fun L => if hi : i ∈ cubicHeadSet κ L then
      ((density (R.cutoff L).S) (inl ⟨i,hi⟩) (inl ⟨i,hi⟩)).re else 0) atTop (𝓝 (α i)) := by
  have ht := (Complex.continuous_re.tendsto _).comp (R.marginal i i)
  simp only [ite_true,Complex.ofReal_re] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop i.2] with L hL
  rw [dite_eq_left (by simp [cubicHeadSet,hL] : i ∈ cubicHeadSet κ L)]
  simp [extended_density,R.corner_eq,corner,cornerB,Matrix.sum_apply,vecMulVec_apply]

def useful (L : ℕ) : ℝ :=
  (density (R.slices L)).trace.re / 2 + (R.cornerB L).trace.re

theorem trace_eq (L : ℕ) : (density (R.cutoff L).S).trace.re = 2 * R.useful L := by
  change (density (extended (R.slices L) (R.root L))).trace.re = _
  rw [extended_density,trace_fromBlocks,trace_diagonal,ordinary,trace_add,R.factor]
  have he : ∑ i, ((R.root L)ᴴ * R.root L) i i = (R.cornerB L).trace := by
    change ((R.root L)ᴴ * R.root L).trace = _
    rw [trace_mul_comm,R.factor]
  rw [he]
  simp only [useful,Complex.add_re]
  ring

end Moments

/-- The support test uses only the ordinary rows of the mixed determinant.
The second set selects columns of the singles square root. -/
def Visible {u : ℕ → CubicState κ} {h : ℕ → ℕ}
    (A : ∀ j, Cut.Realization (u j) (h j)) (R : Moments α) : Prop :=
  ∀ L k (s r : Finset (Index κ L)) (z : Index κ L → ℂ),
    0 < k + r.card → 2 * k + r.card = s.card →
    mixedSquare (pencil (R.slices L) z) (R.root L) s r ≠ 0 →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop,
      ∃ (t : ℕ) (W : Assignment κ (u j).p (h j)),
        t + (k + r.card) = (u j).p ∧ η ≤ massSq (countPiece t (A j) W) ∧
        ∀ ρ q : ℝ, wordWeight α ρ q t W = ∑ i ∈ s, cubicWeight α ρ q i.val

/-- Local input still required from the exchangeable state and the
projected coefficient estimates. No selected tail or spectral weight
approximation is part of this input. -/
def LocalLimit (κ : CubicFormat) : Prop :=
  ∀ (u : ℕ → CubicState κ), (∀ j, (u j).Selected) →
    Tendsto (fun j => (u j).p) atTop atTop →
    ∀ α : CubicLetter κ → ℝ, (∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i))) →
    (∃ i, 0 < α i) →
    ∃ (φ h : ℕ → ℕ) (A : ∀ j, Cut.Realization (u (φ j)) (h j)) (R : Moments α),
      StrictMono φ ∧ Tendsto h atTop atTop ∧
      Tendsto (fun j => (h j : ℝ) / (u (φ j)).p) atTop (𝓝 0) ∧
      Visible (u := u ∘ φ) A R ∧
      ((∃ a : ℕ, 1 ≤ a ∧ ∀ j (S : Finset (Fin (u j).p)),
        S.card = a + 1 → cubicProject S (u j).f = 0) →
        Tendsto R.useful atTop (𝓝 1))

theorem LocalLimit.strips (H : LocalLimit κ) : SelectedStripLimit κ := by
  intro u hu hp α hc ha q ρ hq hρ _
  obtain ⟨φ,h,A,R,hφ,hh,hr,hm,ht⟩ := H u hu hp α hc ha
  refine ⟨φ,R.cutoff,hφ,fun L => R.cap L _ ?_,R.diag_limit,?_,?_⟩
  · intro i
    apply le_trans _ (le_sup' (fun c => α (c,0)) (mem_univ i.1))
    exact le_of_tendsto_of_tendsto (hc i) (hc (i.1,0)) (Eventually.of_forall fun j =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr ((u j).sorted i.1 (Nat.zero_le i.2)))
        (by positivity))
  · intro L b z J hb hJ hd δ hδ
    obtain ⟨hne,k,hk⟩ := remove_aux (R.slices L) (R.root L) z J hd
      (by rw [hJ]; exact even_two_mul _)
    have hb' : k + J.toRight.card = b := by
      have he := card_toLeft_add_card_toRight (u := J)
      omega
    obtain ⟨η,hη,hcount⟩ := hm L k J.toLeft J.toRight (z ∘ inl) (by omega) hk hne
    have hx := count_transfer (u := u ∘ φ) (fun j => hu _) (hp.comp hφ.tendsto_atTop)
      (fun i => (hc i).comp hφ.tendsto_atTop) hh hr hρ hq hb hη hδ
    filter_upwards [hx,hcount] with j hj hcj
    obtain ⟨t,W,he,hg,hw⟩ := hcj
    rw [hb'] at he
    obtain ⟨v,hv,hs,hcost⟩ := hj t he (A j) W hg
    refine ⟨last (u (φ j)).p t,v,hv,hs,?_,?_⟩
    · change t + b = (u (φ j)).p at he
      rw [last_card (by omega : t ≤ (u (φ j)).p)]
      omega
    · rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
      simp only [Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero]
      rw [hw ρ q] at hcost
      exact hcost
  · intro hbudget
    simp_rw [R.trace_eq]
    simpa using (ht hbudget).const_mul 2

end SecantCubic.Cut
