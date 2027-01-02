import AnnularLipschitz

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

attribute [local irreducible] Module.finrank Laplacian.laplacian stdOrthonormalBasis

/-- Apply the fully proved noncritical affine C1 compactness theorem to
    the actual rescalings of the original solution along any converging
    sequence of centers in the selected good annuli. -/
theorem annular_actual_C1 (n : ℕ) (hn : 2≤n) (F f : ℝ→ℝ) (u : E n→ℝ)
    (S a : ℝ) (Q : RadialEnergy.KOWindowSequence F S) (r₀ : ℕ→ℝ)
    (hF : ∀ t,HasDerivAt F (f t) t) (hf : Continuous f)
    (hFn : ∀ t≥S,0≤f t ∧ 0<F t)
    (hPDE : ∀ x : E n,‖x‖<1→ContDiffAt ℝ 2 u x ∧ (Δ u) x=f (u x))
    (hvalues : ∀ (B : ℝ),0<B→∀ (δ : ℝ),0<δ→∀ᶠ j in atTop,∀ x : E n,
      |‖x‖-r₀ j|≤B*Q.h j→‖x‖∈Ioo a 1 ∧
        |u x-Q.c j-Q.P j*(‖x‖-r₀ j)|≤δ*Q.P j*Q.h j)
    (m : ℕ→ℕ) (hm : Tendsto m atTop atTop) (x : ℕ→E n) (e : E n)
    (he : ‖e‖=1) (hxlim : Tendsto x atTop (𝓝 e))
    (hx : ∀ j,|‖x j‖-r₀ (m j)|≤Q.h (m j)/2) :
    ∀ (δ : ℝ),0<δ→∀ᶠ j in atTop,‖(Q.P (m j))⁻¹ • gradient u (x j)-e‖≤δ := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let U := fun j=>annulusRescale u (x j) (Q.P (m j)) (Q.h (m j))
  let G := fun j=>annulusPrimitive F (u (x j)) (Q.P (m j)) (Q.h (m j)) (Q.l (m j))
  let g := fun j=>annulusReaction f (u (x j)) (Q.P (m j)) (Q.h (m j))
  let ε := fun j=>(F (Q.r (m j))-F (Q.l (m j)))/(Q.P (m j))^2
  have hP : ∀ j,0<Q.P (m j) := fun j=>(Q.ordered _).2.2.2.2.1
  have hH : ∀ j,0<Q.h (m j) := fun j=>(Q.ordered _).2.2.2.2.2
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t=>(hF t).continuousAt
  have hFm : MonotoneOn F (Ici S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici S) hFc.continuousOn
    · intro t ht
      exact (hF t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hF t).deriv]
      exact (hFn t (interior_subset ht)).1
  have hU := annular_rescale_values F S a Q r₀ u hvalues m hm x e he hxlim hx
  obtain ⟨hε0,hεL,hGsmall⟩ := annular_primitive_small F S a Q r₀ u hFm
    (fun t ht=>(hFn t ht).2) hvalues m hm x hx
  have hGderiv : ∀ j t,HasDerivAt (G j) (g j t) t :=
    fun j t=>annulusPrimitive_deriv F f (u (x j)) (Q.P (m j)) (Q.h (m j)) (Q.l (m j)) t (hP j) hF
  have hgc : ∀ j,Continuous (g j) := by
    intro j
    unfold g annulusReaction
    fun_prop
  have hGsmall' : ∀ (B : ℝ),0<B→∀ᶠ j in atTop,∀ t∈Icc (-B) B,0≤G j t ∧ G j t≤ε j :=
    fun B hB=>(hGsmall B hB).mono (fun j hj t ht=>(hj t ht).2)
  have heq : ∀ j z,u (Q.h (m j) • z+x j)=u (x j)+Q.P (m j)*Q.h (m j)*U j z := by
    intro j z
    dsimp [U,annulusRescale]
    field_simp [(hP j).ne',(hH j).ne']
    ring
  have hlocal : ∀ᶠ j in atTop,
      (∀ z∈closedBall (0:E n) 2,ContDiffAt ℝ 2 (U j) z ∧ (Δ (U j)) z=g j (U j z) ∧
        0≤g j (U j z)) ∧ (∀ z∈closedBall (0:E n) 2,0≤G j (U j z) ∧ G j (U j z)≤ε j) ∧
      (∀ z∈closedBall (0:E n) 2,|U j z|≤3) := by
    filter_upwards [hU 2 (by norm_num) 1 one_pos,hGsmall 3 (by norm_num)] with j h1 h2
    have hbound : ∀ z∈closedBall (0:E n) 2,|U j z|≤3 := by
      intro z hz
      have hz' : ‖z‖≤2 := by simpa [mem_closedBall,dist_zero_right] using hz
      have h := (h1 z hz').2
      have h' := (abs_real_inner_le_norm e z).trans (by rw [he,one_mul])
      have ht := abs_add_le (U j z-⟪e,z⟫_ℝ) ⟪e,z⟫_ℝ
      rw [sub_add_cancel] at ht
      exact ht.trans (by linarith)
    refine ⟨?_,?_,hbound⟩
    · intro z hz
      have hz' : ‖z‖≤2 := by simpa [mem_closedBall,dist_zero_right] using hz
      have hphys := (h1 z hz').1
      have hP' := hPDE _ hphys.2
      obtain ⟨hC,hΔ⟩ := annulusRescale_semilinear u f (x j) (Q.P (m j)) (Q.h (m j)) (hP j) (hH j) z hP'.1 hP'.2
      have hlarge := (h2 (U j z) (abs_le.mp (hbound z hz))).1
      have hfn := (hFn _ hlarge).1
      refine ⟨hC,hΔ,?_⟩
      change 0≤Q.h (m j)/Q.P (m j)*f (u (x j)+Q.P (m j)*Q.h (m j)*U j z)
      exact mul_nonneg (div_nonneg (hH j).le (hP j).le) hfn
    · intro z hz
      exact (h2 (U j z) (abs_le.mp (hbound z hz))).2
  let L := Real.sqrt (8*(1024+32*(Module.finrank ℝ (E n):ℝ))*6^2+2)
  have hL : 0≤L := Real.sqrt_nonneg _
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlocal.and (hεL.eventually_le_const one_pos))
  let U' := fun j=>U (j+N)
  let G' := fun j=>G (j+N)
  let g' := fun j=>g (j+N)
  let ε' := fun j=>ε (j+N)
  have hLip : ∀ j,∀ a∈closedBall (0:E n) 1,∀ b∈closedBall (0:E n) 1,
      |U' j a-U' j b|≤L*‖a-b‖ := by
    intro j a ha b hb
    obtain ⟨⟨hPDE',hFu,hsize⟩,hE⟩ := hN (j+N) (by omega)
    exact annular_uniform_lipschitz (U (j+N)) (G (j+N)) (g (j+N)) (ε (j+N))
      (hε0 _) hE (hgc _) (hGderiv _) hPDE' hFu hsize a ha b hb
  have hball : closedBall (0:E n) 1⊆closedBall (0:E n) 2 := closedBall_subset_closedBall (by norm_num)
  let p := InnerProductSpace.toDual ℝ (E n) e
  have hp : p≠0 := by
    intro hp0
    have h := (InnerProductSpace.toDual ℝ (E n)).injective
      (hp0.trans (map_zero _).symm)
    change e=0 at h
    rw [h,norm_zero] at he
    norm_num at he
  have hclose : ∀ d>0,∀ᶠ j in atTop,∀ z∈closedBall (0:E n) 1,|U' j z-(0+p z)|≤d := by
    intro d hd
    filter_upwards [(tendsto_add_atTop_nat N).eventually (hU 1 one_pos d hd)] with j hj
    intro z hz
    have hz' : ‖z‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hz
    have hh := (hj z hz').2
    simpa [U',p,InnerProductSpace.toDual_apply_apply,real_inner_comm] using hh
  have hC1 := smallPrimitive_noncritical_affine_C1 (ι:=Fin n) U' G' g' ε' 1 L 0 p hp one_pos hL hLip
    (fun j=>hgc (j+N)) (fun j=>hGderiv (j+N)) (fun j z hz=>(hN (j+N) (by omega)).1.1 z (hball hz))
    (fun B hB=>(tendsto_add_atTop_nat N).eventually (hGsmall' B hB))
    (hεL.comp (tendsto_add_atTop_nat N)) hclose
  intro δ hδ
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hC1 δ hδ)
  filter_upwards [eventually_ge_atTop (M+N), hU 1 one_pos 1 one_pos] with j hj huj
  let i := j-N
  have hi : M ≤ i := by dsimp [i]; omega
  have hij : i+N=j := by dsimp [i]; omega
  have hgr := hM i hi 0 (by simp : (0:E n)∈closedBall 0 (1/16:ℝ))
  have hval0 := hN j (by omega)
  have hxmem : ‖x j‖<1 := by
    have hh := (huj 0 (by simp)).1.2
    simpa using hh
  have horig := (hPDE (x j) hxmem).1
  have hg0 := annulusRescale_gradient u (x j) (Q.P (m j)) (Q.h (m j)) (hH j) 0 (by simpa using horig)
  change ‖gradient (U (i+N)) 0-(InnerProductSpace.toDual ℝ (E n)).symm p‖≤δ at hgr
  rw [hij,show U j=annulusRescale u (x j) (Q.P (m j)) (Q.h (m j)) from rfl,hg0] at hgr
  simpa [p] using hgr

end Brezis
