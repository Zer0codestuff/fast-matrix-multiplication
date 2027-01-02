import ReflectionPDE

open Filter Set
open scoped Topology InnerProductSpace Laplacian
namespace Brezis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def openCap (e : E) (l R : ℝ) : Set E :=
  {x | ‖x‖ < R ∧ l < ⟪e,x⟫_ℝ}

theorem openCap_isOpen (e : E) (l R : ℝ) : IsOpen (openCap e l R) := by
  let L : E →L[ℝ] ℝ := innerSL ℝ e
  change IsOpen ({x : E | ‖x‖ < R} ∩ {x : E | l < L x})
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const L.continuous)

theorem openCap_preconnected (e : E) (l R : ℝ) :
    IsPreconnected (openCap e l R) := by
  let L : E →L[ℝ] ℝ := innerSL ℝ e
  have hh : openCap e l R = Metric.ball (0:E) R ∩ L ⁻¹' Ioi l := by
    ext x; simp [openCap,Metric.mem_ball,dist_zero_right,L]
  rw [hh]
  exact ((convex_ball (0:E) R).inter ((convex_Ioi l).linear_preimage L.toLinearMap)).isPreconnected

theorem closedCap_compact (e : E) (l R : ℝ) : IsCompact (closedCap e l R) := by
  let L : E →L[ℝ] ℝ := innerSL ℝ e
  have h : closedCap e l R = Metric.closedBall (0:E) R ∩ {x | l≤L x} := by
    ext x; simp [closedCap,Metric.mem_closedBall,dist_zero_right,L]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const L.continuous)

/-- The finite moving-plane continuation, for the literal family of
    cap differences. All hypotheses are ordinary joint local continuity,
    sphere/seam boundary signs, and the pointwise linear inequality
    satisfied by actual reflected differences. -/
theorem finite_moving_plane (e : E) (l₀ R d C : ℝ) (w : ℝ → E → ℝ)
    (he : ‖e‖=1) (hl₀ : 0 ≤ l₀) (hR : l₀ < R) (hd : 0 < d) (hC : 0 < C)
    (hn : 0 < Module.finrank ℝ E)
    (hsmall₁ : 3*C < Real.exp (-3)/d^2)
    (hsmall₂ : 3*C < Real.exp (-4)*(2*(Module.finrank ℝ E : ℝ)/(R*d)))
    (hcont : ∀ l ∈ Icc l₀ R, ∀ x ∈ closedCap e l R,
      ContinuousAt (fun p : ℝ × E => w p.1 p.2) (l,x))
    (hseam : ∀ l ∈ Icc l₀ R, ∀ x ∈ closedCap e l R, ⟪e,x⟫_ℝ=l → w l x=0)
    (hsphere : ∀ l ∈ Icc l₀ R, ∀ x ∈ closedCap e l R, ‖x‖=R →
      l < ⟪e,x⟫_ℝ → 0 < w l x)
    (hPDE : ∀ l ∈ Icc l₀ R, ∀ x ∈ openCap e l R,
      ContDiffAt ℝ 2 (w l) x ∧ (Δ (w l)) x ≤ C*|w l x|) :
    ∀ l ∈ Icc l₀ R, ∀ x ∈ closedCap e l R, 0 ≤ w l x := by
  let I := Icc l₀ R
  let Good : Set I := {l | ∀ x ∈ closedCap e l R, 0 ≤ w l x}
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hRp : 0 < R := lt_of_le_of_lt hl₀ hR
  have hboundary : ∀ l ∈ I, ∀ x ∈ closedCap e l R,
      ‖x‖=R ∨ ⟪e,x⟫_ℝ=l → 0 ≤ w l x := by
    intro l hl x hx hh
    by_cases h : ⟪e,x⟫_ℝ=l
    · rw [hseam l hl x hx h]
    · have hlt : l < ⟪e,x⟫_ℝ := lt_of_le_of_ne hx.2 (Ne.symm h)
      exact (hsphere l hl x hx (hh.resolve_right h) hlt).le
  have hGoodne : Good.Nonempty := by
    let l : I := ⟨R,⟨hR.le,le_rfl⟩⟩
    refine ⟨l,?_⟩
    intro x hx
    have hh := real_inner_le_norm e x
    rw [he,one_mul] at hh
    exact hboundary R l.property x hx (Or.inr (by linarith [hx.1,hx.2]))
  have hclosed : IsClosed Good := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro l hl
    have hnot : ¬ ∀ x ∈ closedCap e (l:ℝ) R, 0 ≤ w l x := hl
    push_neg at hnot
    obtain ⟨x,hx,hneg⟩ := hnot
    have hstrict : (l:ℝ) < ⟪e,x⟫_ℝ := lt_of_le_of_ne hx.2 (by
      intro hh
      exact (not_lt_of_ge (hboundary l l.property x hx (Or.inr hh.symm))) hneg)
    have hmap : ContinuousAt (fun q : I => ((q:ℝ),x)) l := by fun_prop
    have hc : ContinuousAt (fun q : I => w q x) l :=
      (hcont l l.property x hx).comp_of_eq hmap rfl
    have hn' : ∀ᶠ q : I in 𝓝 l, w q x < 0 := hc.eventually (Iio_mem_nhds hneg)
    have hp : ∀ᶠ q : I in 𝓝 l, (q:ℝ) < ⟪e,x⟫_ℝ :=
      continuous_subtype_val.continuousAt.eventually (Iio_mem_nhds hstrict)
    filter_upwards [hn',hp] with q hq hq'
    intro hh
    exact (not_lt_of_ge (hh x ⟨hx.1,hq'.le⟩)) hq
  have hstrictgood : ∀ l : I, l ∈ Good → (l:ℝ)<R →
      ∀ x ∈ openCap e l R, 0 < w l x := by
    intro l hl hlt
    apply strong_positive (openCap e l R) (w l) C
      (openCap_isOpen e l R) (openCap_preconnected e l R) hC
    · intro x hx
      exact hl x ⟨hx.1.le,hx.2.le⟩
    · intro x hx
      have hh := hPDE l l.property x hx
      have hp := hl x ⟨hx.1.le,hx.2.le⟩
      exact ⟨hh.1,by simpa [abs_of_nonneg hp] using hh.2⟩
    · let z := R • e
      have hz1 : ‖z‖=R := by simp [z,norm_smul,Real.norm_eq_abs,abs_of_pos hRp,he]
      have hz2 : ⟪e,z⟫_ℝ=R := by simp [z,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
      have hz : z ∈ closedCap e l R := ⟨hz1.le,by rw [hz2]; exact hlt.le⟩
      have hzpos := hsphere l l.property z hz hz1 (by rwa [hz2])
      have hmap : ContinuousAt (fun t : ℝ => ((l:ℝ),t • e)) R := by fun_prop
      have hc : ContinuousAt (fun t : ℝ => w l (t • e)) R := (hcont l l.property z hz).comp_of_eq hmap rfl
      have hp : ∀ᶠ t : ℝ in 𝓝[<] R, 0 < w l (t • e) :=
        eventually_nhdsWithin_of_eventually_nhds (hc.eventually (Ioi_mem_nhds hzpos))
      have ht : ∀ᶠ t : ℝ in 𝓝[<] R, (l:ℝ)<t :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)
      have hR' : ∀ᶠ t : ℝ in 𝓝[<] R, t<R := self_mem_nhdsWithin
      obtain ⟨t,htp,htl,htr⟩ := (hp.and (ht.and hR')).exists
      have htp' : 0 < t := lt_of_le_of_lt (hl₀.trans l.property.1) htl
      exact ⟨t • e,⟨by simpa [norm_smul,Real.norm_eq_abs,abs_of_pos htp',he] using htr,
        by simpa [real_inner_smul_right,real_inner_self_eq_norm_sq,he] using htl⟩,htp⟩
  have hopen : IsOpen Good := by
    apply isOpen_iff_mem_nhds.mpr
    intro l hl
    let K := closedCap e ((l:ℝ)+d) (R-2*d)
    have hK := closedCap_compact e ((l:ℝ)+d) (R-2*d)
    have hKpos : ∀ x ∈ K, 0 < w l x := by
      intro x hx
      have hxl : l.val < ⟪e,x⟫_ℝ := by linarith [hx.2]
      have hxr : ‖x‖<R := by linarith [hx.1]
      have hlt : l.val<R := by
        have hh := real_inner_le_norm e x
        rw [he,one_mul] at hh
        linarith
      exact hstrictgood l hl hlt x ⟨hxr,hxl⟩
    have hnear : ∀ᶠ q : I in 𝓝 l, ∀ x ∈ K, 0 < w q x := by
      apply hK.eventually_forall_of_forall_eventually
      intro x hx
      have hxc : x ∈ closedCap e l R := ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have hmap : ContinuousAt (fun p : I × E => ((p.1:ℝ),p.2)) (l,x) := by fun_prop
      have hc : ContinuousAt (fun p : I × E => w p.1 p.2) (l,x) :=
        (hcont l l.property x hxc).comp_of_eq hmap rfl
      exact hc.eventually (Ioi_mem_nhds (hKpos x hx))
    have hnear' : ∀ᶠ q : I in 𝓝 l, (l:ℝ)-d < (q:ℝ) :=
      continuous_subtype_val.continuousAt.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hnear,hnear'] with q hq hq'
    apply cap_strip_maximum e q R d C (w q) he hRp hd hC.le hn hsmall₁ hsmall₂
    · intro x hx
      have hmap : ContinuousAt (fun y : E => ((q:ℝ),y)) x := by fun_prop
      have hc : ContinuousAt (w q) x := (hcont q q.property x hx).comp_of_eq hmap rfl
      exact hc.continuousWithinAt
    · exact hboundary q q.property
    · intro x hx h1 h2
      apply (hq x _).le
      exact ⟨h2.le,by linarith⟩
    · intro x hx hy
      exact hPDE q q.property x ⟨hx,hy⟩
  have hAll := IsClopen.eq_univ ⟨hclosed,hopen⟩ hGoodne
  intro l hl x hx
  have hmem : (⟨l,hl⟩ : I) ∈ Good := by rw [hAll]; trivial
  exact hmem x hx

/-- The two smallness conditions of the actual strip barrier are always
    satisfied by some positive width. -/
theorem exists_strip_width (R C : ℝ) (N : ℕ) (hR : 0 < R) (hC : 0 < C) (hN : 0<N) :
    ∃ d : ℝ, 0<d ∧ 3*C < Real.exp (-3)/d^2 ∧
      3*C < Real.exp (-4)*(2*(N:ℝ)/(R*d)) := by
  let a := Real.exp (-3)/(3*C+1)
  let b := Real.exp (-4)*(2*(N:ℝ))/(R*(3*C+1))
  let d := min 1 (min a b)/2
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hda : d ≤ a := by
    have hh := min_le_right (1:ℝ) (min a b)
    have hh' := min_le_left a b
    dsimp [d]
    linarith
  have hdb : d ≤ b := by
    have hh := min_le_right (1:ℝ) (min a b)
    have hh' := min_le_right a b
    dsimp [d]
    linarith
  have hd1 : d ≤ 1 := by have hh := min_le_left (1:ℝ) (min a b); dsimp [d]; linarith
  have hdsq : d^2≤d := by nlinarith
  refine ⟨d,hd,?_,?_⟩
  · have hh : d*(3*C+1) ≤ Real.exp (-3) := by
      exact (le_div_iff₀ (by positivity : 0<3*C+1)).mp hda
    apply (lt_div_iff₀ (sq_pos_of_pos hd)).mpr
    have h1 := mul_le_mul_of_nonneg_left hdsq (by positivity : 0≤3*C)
    linarith
  · have hh : d*(R*(3*C+1)) ≤ Real.exp (-4)*(2*(N:ℝ)) :=
      (le_div_iff₀ (by positivity : 0<R*(3*C+1))).mp hdb
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ (mul_pos hR hd)).mpr
    nlinarith [mul_pos hR hd]

/-- Joint local continuity and the linear cap-difference inequality for
    actual reflected classical semilinear solutions. -/
theorem finite_semilinear_moving_plane (e : E) (l₀ R C : ℝ) (f : ℝ → ℝ) (u : E → ℝ)
    (he : ‖e‖=1) (hl₀ : 0 ≤ l₀) (hR : l₀<R) (hC : 0<C)
    (hn : 0<Module.finrank ℝ E)
    (hu : ∀ x, ‖x‖≤R → ContDiffAt ℝ 2 u x)
    (hPDE : ∀ x, ‖x‖<R → (Δ u) x=f (u x))
    (hLip : ∀ x y, ‖x‖≤R → ‖y‖≤R → |f (u x)-f (u y)|≤C*|u x-u y|)
    (hsphere : ∀ l ∈ Icc l₀ R, ∀ x, ‖x‖=R → l<⟪e,x⟫_ℝ →
      u (reflect e l x)<u x) :
    ∀ l ∈ Icc l₀ R, ∀ x ∈ closedCap e l R, u (reflect e l x)≤u x := by
  have hRp : 0<R := lt_of_le_of_lt hl₀ hR
  obtain ⟨d,hd,hsmall₁,hsmall₂⟩ := exists_strip_width R C (Module.finrank ℝ E) hRp hC hn
  let w : ℝ → E → ℝ := fun l x => u x-u (reflect e l x)
  have heq : ∀ l ∈ Icc l₀ R, ∀ x ∈ closedCap e l R,
      0 ≤ w l x := by
    apply finite_moving_plane e l₀ R d C w he hl₀ hR hd hC hn hsmall₁ hsmall₂
    · intro l hl x hx
      have hy : ‖reflect e l x‖≤R :=
        (reflect_norm_le e he l (hl₀.trans hl.1) x hx.2).trans hx.1
      have hxcont : ContinuousAt (fun p : ℝ × E => u p.2) (l,x) :=
        (hu x hx.1).continuousAt.comp continuous_snd.continuousAt
      have hrcont : ContinuousAt (fun p : ℝ × E => reflect e p.1 p.2) (l,x) :=
        (reflect_continuous e).continuousAt
      have hycont : ContinuousAt (fun p : ℝ × E => u (reflect e p.1 p.2)) (l,x) :=
        (hu _ hy).continuousAt.comp_of_eq hrcont rfl
      exact hxcont.sub hycont
    · intro l hl x hx h
      simp [w,reflect_plane_fixed e l x h]
    · intro l hl x hx hr h
      exact sub_pos.mpr (hsphere l hl x hr h)
    · intro l hl x hx
      have hx' : ‖x‖<R := hx.1
      have hy' : ‖reflect e l x‖<R :=
        lt_of_le_of_lt (reflect_norm_le e he l (hl₀.trans hl.1) x hx.2.le) hx'
      let g := u ∘ reflect e l
      have hgc : ContDiffAt ℝ 2 g x := (hu _ hy'.le).comp x (reflect_smooth e l x)
      have huc := hu x hx'.le
      have hL : (Δ (w l)) x = (Δ u) x-(Δ g) x := by
        exact huc.laplacian_sub hgc
      refine ⟨huc.sub hgc,?_⟩
      rw [hL]
      have hLg : (Δ g) x = f (g x) := by
        change (Δ (u ∘ reflect e l)) x = _
        rw [laplacian_reflect e he l u x,hPDE _ hy']
        rfl
      rw [hLg,hPDE x hx']
      exact (le_abs_self _).trans (hLip x (reflect e l x) hx'.le hy'.le)
  exact fun l hl x hx => sub_nonneg.mp (heq l hl x hx)

/-- C1 reactions are Lipschitz on the actual compact range of a continuous
    solution over any finite closed ball. -/
theorem compact_reaction_bound (R : ℝ) (f : ℝ → ℝ) (u : E → ℝ)
    (hf : ContDiff ℝ 1 f)
    (hu : ContinuousOn u (Metric.closedBall (0:E) R)) :
    ∃ C : ℝ, 0<C ∧ ∀ x y, ‖x‖≤R → ‖y‖≤R →
      |f (u x)-f (u y)|≤C*|u x-u y| := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) R).bddAbove_image hu.norm
  let B := max M 1
  have hb : ∀ x, ‖x‖≤R → u x ∈ Icc (-B) B := by
    intro x hx
    have hh := hM (mem_image_of_mem (fun z => ‖u z‖) (by
      simpa [Metric.mem_closedBall,dist_zero_right] using hx : x ∈ Metric.closedBall (0:E) R))
    change ‖u x‖≤M at hh
    rw [Real.norm_eq_abs] at hh
    exact abs_le.mp (hh.trans (le_max_left M 1))
  have hc : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image (hc.norm.continuousOn : ContinuousOn (fun t => ‖deriv f t‖) (Icc (-B) B))
  let C := max A 1
  have hC : 0<C := lt_of_lt_of_le one_pos (le_max_right A 1)
  refine ⟨C,hC,?_⟩
  intro x y hx hy
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=f) (s:=Icc (-B) B) (C:=C)
    (fun t _ => hf.differentiable (by norm_num) t)
    (fun t ht => (hA (mem_image_of_mem (fun t => ‖deriv f t‖) ht)).trans (le_max_left A 1))
    (convex_Icc _ _) (hb y hy) (hb x hx)
  simpa only [Real.norm_eq_abs] using hh

theorem finite_semilinear_moving_plane_C1 (e : E) (l₀ R : ℝ) (f : ℝ → ℝ) (u : E → ℝ)
    (he : ‖e‖=1) (hl₀ : 0 ≤ l₀) (hR : l₀<R)
    (hn : 0<Module.finrank ℝ E) (hf : ContDiff ℝ 1 f)
    (hu : ∀ x, ‖x‖≤R → ContDiffAt ℝ 2 u x)
    (hPDE : ∀ x, ‖x‖<R → (Δ u) x=f (u x))
    (hsphere : ∀ l ∈ Icc l₀ R, ∀ x, ‖x‖=R → l<⟪e,x⟫_ℝ →
      u (reflect e l x)<u x) :
    ∀ l ∈ Icc l₀ R, ∀ x ∈ closedCap e l R, u (reflect e l x)≤u x := by
  obtain ⟨C,hC,hLip⟩ := compact_reaction_bound R f u hf
    (fun x hx => (hu x (by simpa [Metric.mem_closedBall,dist_zero_right] using hx)).continuousAt.continuousWithinAt)
  exact finite_semilinear_moving_plane e l₀ R C f u he hl₀ hR hC hn hu hPDE hLip hsphere

end Brezis
