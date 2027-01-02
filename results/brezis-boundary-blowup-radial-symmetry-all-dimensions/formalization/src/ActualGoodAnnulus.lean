import AnnularActualC1
import LargeSolutionConclusion

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

attribute [local irreducible] Module.finrank Laplacian.laplacian stdOrthonormalBasis

/-- Uniform strict forward derivative throughout the actual good annulus
    away from the equatorial strip, by the genuine affine C1 compactness
    contradiction. -/
theorem annular_positive_derivative (n : ℕ) (hn : 2≤n) (F f : ℝ→ℝ) (u : E n→ℝ)
    (S a : ℝ) (Q : RadialEnergy.KOWindowSequence F S) (r₀ : ℕ→ℝ)
    (hF : ∀ t,HasDerivAt F (f t) t) (hf : Continuous f)
    (hFn : ∀ t≥S,0≤f t ∧ 0<F t)
    (hPDE : ∀ x : E n,‖x‖<1→ContDiffAt ℝ 2 u x ∧ (Δ u) x=f (u x))
    (hvalues : ∀ (B : ℝ),0<B→∀ (δ : ℝ),0<δ→∀ᶠ j in atTop,∀ x : E n,
      |‖x‖-r₀ j|≤B*Q.h j→‖x‖∈Ioo a 1 ∧
        |u x-Q.c j-Q.P j*(‖x‖-r₀ j)|≤δ*Q.P j*Q.h j)
    (hr0 : ∀ j,r₀ j∈Ioo a 1) (hrL : Tendsto r₀ atTop (𝓝 1))
    (e : E n) (he : ‖e‖=1) (l₀ : ℝ) (hl : 0<l₀) :
    ∀ᶠ j in atTop,∀ z : E n,r₀ j-Q.h j/2≤‖z‖→‖z‖≤r₀ j→l₀/2≤⟪e,z⟫_ℝ→
       0<fderiv ℝ u z e := by
  by_contra hb
  have hbad : ∃ᶠ j in atTop,∃ z : E n,r₀ j-Q.h j/2≤‖z‖ ∧ ‖z‖≤r₀ j ∧
      l₀/2≤⟪e,z⟫_ℝ ∧ fderiv ℝ u z e≤0 := by
    refine (not_eventually.mp hb).mono ?_
    intro j hj
    push_neg at hj
    exact hj
  choose m hm x hx using frequently_atTop.mp hbad
  have hmL : Tendsto m atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hj.trans (hm j)
  have hc : ∀ j,x j∈closedBall (0:E n) 1 := fun j=>by
    simp only [mem_closedBall,dist_zero_right]
    exact (hx j).2.1.trans (hr0 (m j)).2.le
  obtain ⟨v,hv,φ,hφ,hlim⟩ := (isCompact_closedBall (0:E n) 1).tendsto_subseq hc
  let m' := m ∘ φ
  let x' := x ∘ φ
  have hm' := hmL.comp hφ.tendsto_atTop
  have hx' : ∀ j,r₀ (m' j)-Q.h (m' j)/2≤‖x' j‖ ∧ ‖x' j‖≤r₀ (m' j) ∧
      l₀/2≤⟪e,x' j⟫_ℝ ∧ fderiv ℝ u (x' j) e≤0 := fun j=>hx (φ j)
  have hnorm := (continuous_norm.tendsto v).comp hlim
  have hrl : Tendsto (fun j=>r₀ (m' j)) atTop (𝓝 1) := hrL.comp hm'
  have hhl : Tendsto (fun j=>Q.h (m' j)/2) atTop (𝓝 (0/2)) := (Q.smallScale.comp hm').div_const 2
  have hv1 : ‖v‖=1 := le_antisymm (le_of_tendsto_of_tendsto hnorm hrl
    (Filter.Eventually.of_forall fun j=>(hx' j).2.1))
    (le_of_tendsto_of_tendsto (by simpa only [zero_div,sub_zero] using hrl.sub hhl) hnorm
      (Filter.Eventually.of_forall fun j=>(hx' j).1))
  have hinner : l₀/2≤⟪e,v⟫_ℝ := ge_of_tendsto
    ((continuous_const.inner continuous_id).tendsto v |>.comp hlim)
    (Filter.Eventually.of_forall fun j=>(hx' j).2.2.1)
  have hnear : ∀ j,|‖x' j‖-r₀ (m' j)|≤Q.h (m' j)/2 := by
    intro j
    rw [abs_le]
    constructor <;> linarith [(hx' j).1,(hx' j).2.1,(Q.ordered (m' j)).2.2.2.2.2]
  have hgr := annular_actual_C1 n hn F f u S a Q r₀ hF hf hFn hPDE hvalues m' hm' x' v hv1 hlim hnear (l₀/4) (by positivity)
  obtain ⟨j,hj⟩ := hgr.exists
  let D := (Q.P (m' j))⁻¹ • gradient u (x' j)-v
  have hnormD : ‖D‖≤l₀/4 := hj
  have hD : |⟪D,e⟫_ℝ|≤l₀/4 := (abs_real_inner_le_norm D e).trans (by rw [he,mul_one]; exact hnormD)
  have hDe : ⟪D,e⟫_ℝ=(Q.P (m' j))⁻¹*fderiv ℝ u (x' j) e-⟪e,v⟫_ℝ := by
    dsimp [D]
    rw [inner_sub_left,real_inner_smul_left,inner_gradient_left,←real_inner_comm v e]
  rw [hDe] at hD
  have hneg : (Q.P (m' j))⁻¹*fderiv ℝ u (x' j) e≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Q.ordered (m' j)).2.2.2.2.1.le) (hx' j).2.2.2
  linarith [(abs_le.mp hD).1]

/-- The actual original solution satisfies the exact geometric good
    annulus condition used by the already verified moving-plane argument. -/
theorem actual_good_annulus (n : ℕ) (hn : 2≤n) (F f : ℝ→ℝ) (u : E n→ℝ)
    (hf : ContDiff ℝ 1 f) (hKO : KellerOsserman f F) (hu : LargeSolution f u) :
    GoodAnnulusCondition u := by
  obtain ⟨S,a,Q,r₀,hFn,hrL,hr0,hvalues,hgap⟩ := actual_affine_annulus_values n hn F f u hf hKO hu
  have hopen : IsOpen (unitBall n) := isOpen_ball
  have hPDE : ∀ x : E n,‖x‖<1→ContDiffAt ℝ 2 u x ∧ (Δ u) x=f (u x) := by
    intro x hx
    have hmem : x∈unitBall n := by simpa [unitBall,mem_ball,dist_zero_right] using hx
    have hc : ContDiffAt ℝ 2 u x := hu.1.contDiffAt (hopen.mem_nhds hmem)
    have hs : UniqueDiffOn ℝ (unitBall n) := hopen.uniqueDiffOn
    have hh := hu.2.1 x hmem
    rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ hs hmem,
        iteratedFDerivWithin_eq_iteratedFDeriv hs hc hmem] at hh
    exact ⟨hc,by rwa [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]⟩
  intro e he l₀ r hl₀ hlr hr
  have hgrad := annular_positive_derivative n hn F f u S a Q r₀ hKO.1 hf.continuous hFn hPDE hvalues hr0 hrL e he l₀ hl₀
  have hRprod : Tendsto (fun j=>r₀ j*Q.h j) atTop (𝓝 0) := by simpa using hrL.mul Q.smallScale
  obtain ⟨j,hj⟩ := ((hrL.eventually_const_lt hr).and
    ((hrL.eventually_const_lt (by norm_num : (1/2:ℝ)<1)).and
    ((Q.smallScale.eventually_lt_const one_pos).and
    ((hRprod.eventually_le_const (sq_pos_of_pos hl₀)).and (hgap.and hgrad))))).exists
  refine ⟨r₀ j,Q.h j,hj.1,(hr0 j).2,(Q.ordered j).2.2.2.2.2,?_,hj.2.2.2.1,hj.2.2.2.2.1,hj.2.2.2.2.2⟩
  linarith [hj.2.1,hj.2.2.1]

/-- The literal original unrestricted Brézis conjecture, in every
    dimension at least two. This is the exact full theorem statement. -/
theorem brezis_boundary_blowup_all_dimensions : Statement := by
  intro n hn f F u hf hKO hu
  exact radialStrict_from_good_annuli hn f u hf hu (actual_good_annulus n hn F f u hf hKO hu)

#print axioms brezis_boundary_blowup_all_dimensions

end Brezis
