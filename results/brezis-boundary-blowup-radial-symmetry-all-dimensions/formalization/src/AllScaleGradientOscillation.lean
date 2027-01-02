import SemilinearDilation

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem normalizedDilation_preserves_lipschitz (u : V→ℝ) (x₀ : V) (r : ℝ)
    (hr : 0<r) (x y : V) (L : ℝ)
    (h : |u (r • x+x₀)-u (r • y+x₀)|≤L*‖(r • x+x₀)-(r • y+x₀)‖) :
    |normalizedDilation u x₀ r x-normalizedDilation u x₀ r y|≤L*‖x-y‖ := by
  unfold normalizedDilation
  rw [←sub_div,show u (r • x+x₀)-u x₀-(u (r • y+x₀)-u x₀)=
      u (r • x+x₀)-u (r • y+x₀) by ring,abs_div,abs_of_pos hr]
  rw [show (r • x+x₀)-(r • y+x₀)=r • (x-y) by module,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at h
  exact (div_le_iff₀ hr).mpr (by convert h using 1 <;> ring)

theorem normalizedDilation_close_affine (u : V→ℝ) (x₀ : V) (r : ℝ)
    (hr : 0<r) (p : V→L[ℝ] ℝ) (c d : ℝ) (x : V)
    (h₁ : |u (r • x+x₀)-(c+p (r • x+x₀))|≤d)
    (h₂ : |u x₀-(c+p x₀)|≤d) :
    |normalizedDilation u x₀ r x-p x|≤2*d/r := by
  have hh : normalizedDilation u x₀ r x-p x=
      ((u (r • x+x₀)-(c+p (r • x+x₀)))-(u x₀-(c+p x₀)))/r := by
    unfold normalizedDilation
    rw [map_add,map_smul,smul_eq_mul]
    field_simp [hr.ne']
    ring
  rw [hh,abs_div,abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  linarith [abs_sub (u (r • x+x₀)-(c+p (r • x+x₀))) (u x₀-(c+p x₀))]

theorem normalizedDilation_inside (x₀ x : V) (r R T : ℝ)
    (hr : 0<r) (hc : x₀∈closedBall (0:V) (R/2))
    (hx : x∈closedBall (0:V) T) (hrT : r*T≤R/2) :
    r • x+x₀∈closedBall (0:V) R := by
  have hc' : ‖x₀‖≤R/2 := by simpa [mem_closedBall,dist_zero_right] using hc
  have hx' : ‖x‖≤T := by simpa [mem_closedBall,dist_zero_right] using hx
  rw [mem_closedBall,dist_zero_right]
  have h := norm_add_le (r • x) x₀
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr] at h
  linarith [mul_le_mul_of_nonneg_left hx' hr.le]

/-- All-scale quadratic gradient oscillation in the actual normalized unit
    balls vanishes for uniformly affine-convergent small-primitive fields.
    The integral uses the genuine derivative of the local rescaling;
    conversion to physical balls is ordinary Haar homothety. -/
theorem allScale_gradient_oscillation (u : ℕ→V→ℝ) (F f : ℕ→ℝ→ℝ) (ε : ℕ→ℝ)
    (R L c : ℝ) (p₀ : V→L[ℝ] ℝ) (hR : 0<R) (hL : 0≤L)
    (hLip : ∀ j,∀ x∈closedBall (0:V) R,∀ y∈closedBall (0:V) R,|u j x-u j y|≤L*‖x-y‖)
    (hf : ∀ j,Continuous (f j)) (hF : ∀ j t,HasDerivAt (F j) (f j t) t)
    (hPDE : ∀ j x,x∈closedBall (0:V) R→ContDiffAt ℝ 2 (u j) x ∧
      (Δ (u j)) x=f j (u j x) ∧ 0≤f j (u j x))
    (hsmall : ∀ (B : ℝ),0<B→∀ᶠ j in atTop,∀ t∈Set.Icc (-B) B,0≤F j t ∧ F j t≤ε j)
    (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ d>0,∀ᶠ j in atTop,∀ x∈closedBall (0:V) R,|u j x-(c+p₀ x)|≤d) :
    ∀ τ>0,∀ᶠ j in atTop,∀ x₀∈closedBall (0:V) (R/2),∀ r>0,r≤R/16→
      ∃ p : V→L[ℝ] ℝ,(∫ x in closedBall (0:V) 1,gradientSquare (normalizedDilation (u j) x₀ r-(p:V→ℝ)) x)≤τ := by
  intro τ hτ
  by_contra hn
  have hfreq := frequently_atTop.mp (not_eventually.mp hn)
  have hbad : ∀ n : ℕ,∃ j≥n,∃ x₀∈closedBall (0:V) (R/2),∃ r>0,r≤R/16 ∧
      ∀ p : V→L[ℝ] ℝ,τ<(∫ x in closedBall (0:V) 1,gradientSquare (normalizedDilation (u j) x₀ r-(p:V→ℝ)) x) := by
    intro n
    obtain ⟨j,hj,h⟩ := hfreq n
    push_neg at h
    exact ⟨j,hj,h⟩
  choose j hj x₀ hx₀ r hr hrR hbad using hbad
  have hjlim : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  let U := fun n=>normalizedDilation (u (j n)) (x₀ n) (r n)
  let A := fun n=>u (j n) (x₀ n)
  let FF := fun n=>normalizedPrimitive (F (j n)) (A n) (r n)
  let ff := fun n=>normalizedReaction (f (j n)) (A n) (r n)
  have hcz : ∀ n (z:V),z ∈ closedBall (0:V) 8→ContDiffAt ℝ 2 (U n) z ∧ 0≤(Δ (U n)) z := by
    intro n z hz
    have hz' := normalizedDilation_inside (x₀ n) z (r n) R 8 (hr n) (hx₀ n) hz (by linarith [hrR n])
    have hh := hPDE (j n) _ hz'
    refine ⟨normalizedDilation_C2 _ _ _ _ hh.1,?_⟩
    rw [show U n=normalizedDilation (u (j n)) (x₀ n) (r n) by rfl,
      normalizedDilation_laplacian _ _ _ (hr n) _ hh.1,hh.2.1]
    exact mul_nonneg (hr n).le hh.2.2
  have hpΔ : ∀ z : V,(Δ (p₀:V→ℝ)) z=0 := by
    intro z
    simpa only [sub_zero] using affine_laplacian_zero p₀ (0:V) z
  let C : ℝ := ∫ z,|(Δ (ballTrim 2 (0:V))) z|
  have hC : 0≤C := integral_nonneg (fun _=>abs_nonneg _)
  let e := min 1 (τ/(4*(C+1)))
  have he : 0<e := lt_min zero_lt_one (by positivity)
  have hsmallE : 2*e^2*C≤τ := by
    have he1 : e≤1 := min_le_left _ _
    have he2 : e≤τ/(4*(C+1)) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0<4*(C+1))).mp he2
    nlinarith [mul_nonneg he.le hC,mul_nonneg (sub_nonneg.mpr he1) (mul_nonneg he.le hC)]
  have hrzero : Tendsto r atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro a ha
    filter_upwards [hjlim.eventually (hclose (a*e/2) (by positivity))] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_pos (hr n)]
    by_contra hno
    have han : a≤r n := le_of_not_gt hno
    have hprox : ∀ z∈closedBall (0:V) 8,|U n z-p₀ z|≤e := by
      intro z hz
      have hz' := normalizedDilation_inside (x₀ n) z (r n) R 8 (hr n) (hx₀ n) hz (by linarith [hrR n])
      have hc' : x₀ n∈closedBall (0:V) R := closedBall_subset_closedBall (by linarith) (hx₀ n)
      have hh := normalizedDilation_close_affine (u (j n)) (x₀ n) (r n) (hr n) p₀ c (a*e/2) z (hn _ hz') (hn _ hc')
      apply hh.trans
      apply (div_le_iff₀ (hr n)).mpr
      nlinarith [mul_le_mul_of_nonneg_right han he.le]
    have hE := local_subharmonic_gradient_error (U n) (p₀:V→ℝ) 0 8 e (by norm_num) he.le
      (hcz n) (fun z hz=>⟨p₀.contDiff.contDiffAt,hpΔ z⟩) hprox
    norm_num at hE
    have hh : (∫ x in closedBall (0:V) 1,gradientSquare (U n-(p₀:V→ℝ)) x)≤2*e^2*C := hE
    exact (not_le_of_gt (hbad n p₀)) (hh.trans hsmallE)
  have hinside : ∀ T>0,∀ᶠ n in atTop,∀ z∈closedBall (0:V) T,
      r n • z+x₀ n∈closedBall (0:V) R := by
    intro T hT
    have hh := hrzero.eventually (Iio_mem_nhds (show 0<R/(2*T) by positivity))
    filter_upwards [hh] with n hn
    intro z hz
    apply normalizedDilation_inside _ _ _ _ _ (hr n) (hx₀ n) hz
    have hp := (lt_div_iff₀ (by positivity : 0<2*T)).mp hn
    nlinarith
  have hUzero : ∀ n,U n 0=0 := by intro n; simp [U,normalizedDilation]
  have hULip : ∀ T>0,∀ᶠ n in atTop,∀ x∈closedBall (0:V) T,∀ y∈closedBall (0:V) T,
      |U n x-U n y|≤L*‖x-y‖ := by
    intro T hT
    filter_upwards [hinside T hT] with n hn
    intro x hx y hy
    exact normalizedDilation_preserves_lipschitz _ _ _ (hr n) x y L (hLip (j n) _ (hn _ hx) _ (hn _ hy))
  have hff : ∀ n,Continuous (ff n) := fun n=>continuous_const.mul
    ((hf (j n)).comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hFF : ∀ n t,HasDerivAt (FF n) (ff n t) t := fun n t=>normalizedPrimitive_deriv _ _ _ _ _ (hF (j n))
  have hUPDE : ∀ T>0,∀ᶠ n in atTop,∀ z∈closedBall (0:V) T,
      ContDiffAt ℝ 2 (U n) z ∧ (Δ (U n)) z=ff n (U n z) ∧ 0≤ff n (U n z) := by
    intro T hT
    filter_upwards [hinside T hT] with n hn
    intro z hz
    have hh := hPDE (j n) _ (hn _ hz)
    refine ⟨normalizedDilation_C2 _ _ _ _ hh.1,
      normalizedDilation_semilinear _ _ _ _ (hr n) _ hh.1 hh.2.1,?_⟩
    have heq : A n+r n*U n z=u (j n) (r n • z+x₀ n) := by
      dsimp [A,U,normalizedDilation]
      field_simp [(hr n).ne']
      ring
    change 0≤r n*f (j n) (A n+r n*U n z)
    rw [heq]
    exact mul_nonneg (hr n).le hh.2.2
  have hFFsmall : ∀ (B : ℝ),0<B→∀ᶠ n in atTop,∀ t∈Set.Icc (-B) B,0≤FF n t ∧ FF n t≤ε (j n) := by
    intro B hB
    let D := |c|+‖p₀‖*R+1+R*B/16+1
    have hD : 0<D := by dsimp [D]; positivity
    filter_upwards [hjlim.eventually (hsmall D hD),hjlim.eventually (hclose 1 zero_lt_one)] with n hn hnclose
    intro t ht
    have hc' : x₀ n∈closedBall (0:V) R := closedBall_subset_closedBall (by linarith) (hx₀ n)
    have hnrad : ‖x₀ n‖≤R := by simpa [mem_closedBall,dist_zero_right] using hc'
    have hA : |A n|≤|c|+‖p₀‖*R+1 := by
      have h := abs_add_le (u (j n) (x₀ n)-(c+p₀ (x₀ n))) (c+p₀ (x₀ n))
      rw [show u (j n) (x₀ n)-(c+p₀ (x₀ n))+(c+p₀ (x₀ n))=u (j n) (x₀ n) by ring] at h
      have hp := p₀.le_opNorm (x₀ n)
      rw [Real.norm_eq_abs] at hp
      dsimp [A]
      linarith [hnclose _ hc',abs_add_le c (p₀ (x₀ n)),mul_le_mul_of_nonneg_left hnrad (norm_nonneg p₀)]
    have ht' : |t|≤B := abs_le.mpr ht
    have hrt : |r n*t|≤R*B/16 := by
      rw [abs_mul,abs_of_pos (hr n)]
      nlinarith [mul_le_mul_of_nonneg_left ht' (hr n).le,mul_le_mul_of_nonneg_right (hrR n) hB.le]
    have hIn : A n+r n*t∈Set.Icc (-D) D := by
      apply abs_le.mp
      dsimp [D]
      linarith [abs_add_le (A n) (r n*t)]
    exact hn _ hIn
  obtain ⟨ψ,p,hψ,hconv,hgrad⟩ := smallPrimitive_affine_blowup U FF ff (ε ∘ j) L hL hUzero
    hULip hff hFF hUPDE hFFsmall (hε.comp hjlim)
  obtain ⟨n,hn⟩ := (hgrad 1 zero_lt_one τ hτ).exists
  exact (not_le_of_gt (hbad (ψ n) p)) hn

end Brezis
