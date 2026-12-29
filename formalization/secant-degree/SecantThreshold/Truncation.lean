import SecantThreshold.Auxiliary

noncomputable section
namespace SecantThreshold
open Matrix Finset Sum Filter Topology
open scoped Classical ComplexOrder MatrixOrder
abbrev Letter := Fin 3 × ℕ
def headSet (L : ℕ) : Finset Letter := univ ×ˢ range L
abbrev Head (L : ℕ) := ↥(headSet L)

theorem head_mono {H L : ℕ} (h : H ≤ L) : headSet H ⊆ headSet L :=
  product_subset_product subset_rfl (range_mono h)

structure Realization (α : Letter → ℝ) where
  X : Letter → Matrix Letter Letter ℂ
  B : Matrix Letter Letter ℂ
  skew : ∀ e, (X e)ᵀ = -X e
  pairs : ∀ e i j, X e i j ≠ 0 → i.1 ≠ j.1 ∧ i.1 ≠ e.1 ∧ j.1 ≠ e.1
  b : ∀ L, Matrix (Head L) (Head L) ℂ
  selfadj : ∀ L, (b L)ᴴ = b L
  positive : ∀ L, (b L).PosSemidef
  bank : ∀ L (i j : Head L), i.val.1 ≠ j.val.1 → b L i j = 0
  factor : ∀ L, b L * (b L)ᴴ = B.submatrix Subtype.val Subtype.val
  eq9 : ∀ i j, Tendsto (fun L => (∑ e ∈ headSet L, ∑ k ∈ headSet L,
    X e i k * star (X e j k)) + B i j) atTop (𝓝 (if i = j then (α i : ℂ) else 0))

namespace Realization
variable {α : Letter → ℝ} (R : Realization α)
def slices (L : ℕ) (e : Head L) : Matrix (Head L) (Head L) ℂ :=
  (R.X e).submatrix Subtype.val Subtype.val

def corner (H L : ℕ) : Matrix (Head H) (Head H) ℂ :=
  (∑ e ∈ headSet L, ∑ k ∈ headSet L,
    let v := fun i : Head H => R.X e i k
    vecMulVec v (star v)) + R.B.submatrix Subtype.val Subtype.val

theorem corner_limit (H : ℕ) :
    Tendsto (R.corner H) atTop (𝓝 (diagonal (fun i : Head H => (α i : ℂ)))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa [vecMulVec_apply,corner,diagonal_apply,Matrix.sum_apply] using R.eq9 i j

theorem corner_eq (L : ℕ) : ordinary (R.slices L) (R.b L) = R.corner L L := by
  rw [ordinary,R.factor]
  congr 1
  ext i j
  simp only [density,slices,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    submatrix_apply,vecMulVec_apply,Pi.star_apply]
  rw [← sum_attach (headSet L)]
  apply sum_congr rfl
  intro e _
  rw [← sum_attach (headSet L)]
  rfl

theorem corner_cap (L : ℕ) (m : ℝ) (hm : ∀ i, α i ≤ m) :
    ordinary (R.slices L) (R.b L) ≤ (m : ℂ) • (1 : Matrix (Head L) (Head L) ℂ) := by
  rw [R.corner_eq]
  refine le_trans (ge_of_tendsto (R.corner_limit L) ?_) ?_
  · filter_upwards [eventually_ge_atTop L] with n hn
    unfold corner
    apply add_le_add_left
    have pos (e k : Letter) := (posSemidef_vecMulVec_self_star
      (fun i : Head L => R.X e i k)).nonneg
    exact (sum_le_sum (s := headSet L) fun e _ =>
      sum_le_sum_of_subset_of_nonneg (head_mono hn) fun k _ _ => pos e k).trans
      (sum_le_sum_of_subset_of_nonneg (head_mono hn) fun e _ _ =>
        sum_nonneg fun k _ => pos e k)
  · rw [Matrix.le_iff]
    have eq : (m : ℂ) • (1 : Matrix (Head L) (Head L) ℂ) - diagonal (fun i : Head L => (α i : ℂ)) =
        diagonal (fun i : Head L => (m : ℂ) - α i) := by
      ext i j
      simp [Matrix.one_apply,diagonal_apply]
      split <;> simp
    rw [eq]
    exact PosSemidef.diagonal (fun i => sub_nonneg.mpr (by simpa using hm i))

def mass (L : ℕ) (i : Letter) : ℝ :=
  ((∑ e ∈ headSet L, ∑ k ∈ headSet L, R.X e i k * star (R.X e i k)) + R.B i i).re

theorem diag_eq (L : ℕ) (i : Head L) :
    (density (extended (R.slices L) (R.b L)) (inl i) (inl i)).re = R.mass L i := by
  rw [extended_density,fromBlocks_apply₁₁, R.corner_eq]
  simp [vecMulVec_apply,corner,Matrix.sum_apply,mass]

theorem weighted_limit (w : Letter → ℝ) (hw : ∀ i, 0 ≤ w i) (ρ : ℝ)
    (hρ : Tendsto (fun L => ∑ i ∈ headSet L, w i * α i) atTop (𝓝 ρ)) :
    Tendsto (fun L => ∑ i ∈ headSet L, w i * R.mass L i) atTop (𝓝 ρ) := by
  have point (i) : Tendsto (fun L => R.mass L i) atTop (𝓝 (α i)) := by
    simpa [mass,Function.comp_def] using (Complex.continuous_re.tendsto _).comp (R.eq9 i i)
  have mono {L n : ℕ} (h : L ≤ n) (i) : R.mass L i ≤ R.mass n i := by
    apply (Complex.le_def.mp _).1
    apply add_le_add_left
    exact (sum_le_sum (s := headSet L) fun e _ =>
      sum_le_sum_of_subset_of_nonneg (head_mono h) fun k _ _ => mul_star_self_nonneg _).trans
      (sum_le_sum_of_subset_of_nonneg (head_mono h) fun e _ _ =>
        sum_nonneg fun k _ => mul_star_self_nonneg _)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨H,hH⟩ := (hρ.eventually (lt_mem_nhds ha)).exists
    have t : Tendsto (fun L => ∑ i ∈ headSet H, w i * R.mass L i) atTop
        (𝓝 (∑ i ∈ headSet H, w i * α i)) :=
      tendsto_finsetSum _ fun i _ => (point i).const_mul _
    filter_upwards [eventually_ge_atTop H, t.eventually (lt_mem_nhds hH)] with L hl ht
    apply lt_of_lt_of_le ht
    apply sum_le_sum_of_subset_of_nonneg (head_mono hl)
    intro i hi _
    apply mul_nonneg (hw i)
    rw [← R.diag_eq L ⟨i,hi⟩]
    apply (Complex.nonneg_iff.mp _).1
    apply PosSemidef.diag_nonneg
    exact (show 0 ≤ density (extended (R.slices L) (R.b L)) from
      sum_nonneg fun _ _ => (posSemidef_self_mul_conjTranspose _).nonneg).posSemidef
  · intro a ha
    filter_upwards [hρ.eventually (gt_mem_nhds ha)] with L hl
    exact lt_of_le_of_lt (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (ge_of_tendsto (point i) (by filter_upwards [eventually_ge_atTop L] with n hn; exact mono hn i))
      (hw i)) hl

def Witness (L k : ℕ) (s t : Finset (Head L)) (z : Head L → ℂ) : Prop :=
  2*k + t.card = s.card ∧ mixedSquare (pencil (R.slices L) z) (R.b L) s t ≠ 0

set_option maxHeartbeats 600000 in
theorem truncation_witness (w : Letter → ℝ) (hw : ∀ i, 0 ≤ w i) (m ρ η : ℝ)
    (hm : ∀ i, α i ≤ m) (hp : 0 < m) (hr : m ≤ ρ) (hη : 0 < η)
    (hρ : Tendsto (fun L => ∑ i ∈ headSet L, w i * α i) atTop (𝓝 ρ)) :
    ∃ L k s t z, R.Witness L k s t z ∧ 1 / (2 + η) < ∑ i ∈ s, w i.val := by
  have hlt : 1 / (2 + η) < ρ / (2*m) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨L,hl⟩ := (((R.weighted_limit w hw ρ hρ).div_const (2*m)).eventually
    (lt_mem_nhds hlt)).exists
  have hs : ∀ e, (R.slices L e)ᵀ = -R.slices L e := by
    intro e
    ext i j
    exact congrArg (fun M : Matrix Letter Letter ℂ => M i j) (R.skew e)
  let W := Sum.elim (fun i : Head L => w i.val) (fun _ : Head L => (0 : ℝ))
  have cap := extended_cap _ _ m (R.selfadj L) (R.corner_cap L m hm)
  obtain ⟨y,J,hn,he,hj⟩ := weighted_skew_rank _ m hp (extended_skew _ _ hs) cap W
    (by rintro (i|i); exact hw _; exact le_rfl)
  obtain ⟨hd,k,hk⟩ := remove_aux _ _ y J hn he
  refine ⟨L,k,J.toLeft,J.toRight,y ∘ inl,⟨hk,hd⟩,?_⟩
  rw [Fintype.sum_sum_type, sum_sum_eq_sum_toLeft_add_sum_toRight] at hj
  simp only [W,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero,R.diag_eq] at hj
  rw [← sum_attach (headSet L)] at hl
  exact lt_of_lt_of_le hl hj
end Realization
end SecantThreshold
