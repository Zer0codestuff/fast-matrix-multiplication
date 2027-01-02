import NestedDivCurl

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral

theorem cube_inner_ball (I : Box ι) (s r : ℝ) (hr : r<s)
    (hw : ∀ i,I.upper i-I.lower i=2*s) :
    closedBall (cubeCenter I) r⊆coordBoxSet I := by
  intro x hx
  change WithLp.ofLp x∈(I : Set (ι→ℝ))
  intro i
  have hh : ‖x-cubeCenter I‖≤r := by simpa [mem_closedBall,dist_eq_norm] using hx
  have hc : |(x-cubeCenter I) i|≤‖x-cubeCenter I‖ := PiLp.norm_apply_le (x-cubeCenter I) i
  change x i∈Ioc (I.lower i) (I.upper i)
  have he : |x i-(I.lower i+I.upper i)/2|≤r := hc.trans hh
  rw [abs_le] at he
  constructor <;> linarith [he.1,he.2,hw i]

theorem coordBoxSet_subset_closedBox (I : Box ι) :
    coordBoxSet I⊆(MeasurableEquiv.toLp 2 (ι→ℝ)).symm ⁻¹' Box.Icc I :=
  fun _ hx=>Box.coe_subset_Icc hx

theorem coordBoxSet_integrableOn (I : Box ι) (g : CoordSpace ι→ℝ)
    (hg : Continuous g) : IntegrableOn g (coordBoxSet I) volume := by
  apply IntegrableOn.mono_set _ (coordBoxSet_subset_closedBox I)
  apply hg.continuousOn.integrableOn_compact
  have he : (MeasurableEquiv.toLp 2 (ι→ℝ)).symm ⁻¹' Box.Icc I =
      (WithLp.toLp 2) '' Box.Icc I := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy
  rw [he]
  exact I.isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : ι=>ℝ))

theorem physical_cube_tail_integral (I : Box ι) (B : CoordSpace ι→CoordSpace ι)
    (t : ℝ) (hB : Measurable B) :
    (∫ x in (I : Set (ι→ℝ))∩{y|t<‖B (WithLp.toLp 2 y)‖},‖B (WithLp.toLp 2 x)‖^2)=
      ∫ x in coordBoxSet I∩{y|t<‖B y‖},‖B x‖^2 := by
  let T := {y|t<‖B y‖}
  let T₀ := {y : ι→ℝ|t<‖B (WithLp.toLp 2 y)‖}
  have hTm : MeasurableSet T := measurableSet_lt measurable_const hB.norm
  have hT₀m : MeasurableSet T₀ :=
    hTm.preimage (MeasurableEquiv.toLp 2 (ι→ℝ)).measurable
  let f := T.indicator (fun x=>‖B x‖^2)
  have he : (fun x : ι→ℝ=>f (WithLp.toLp 2 x))=T₀.indicator (fun x=>‖B (WithLp.toLp 2 x)‖^2) := by
    funext x
    by_cases h : x∈T₀
    · have h' : WithLp.toLp 2 x∈T := h
      simp [f,h,h']
    · have h' : WithLp.toLp 2 x∉T := h
      simp [f,h,h']
  have hh := coordBoxSet_integral I f
  rw [he,integral_indicator hT₀m,Measure.restrict_restrict hT₀m,Set.inter_comm T₀] at hh
  unfold f at hh
  rw [integral_indicator hTm,Measure.restrict_restrict hTm,Set.inter_comm T] at hh
  exact hh

/-- Literal dyadic relative-tail theorem transferred to physical Euclidean
    cubes for a genuine continuous vector field. -/
theorem physical_cube_relative_tail (I : Box ι) (hI : Dyadic.IsCube I)
    (B : CoordSpace ι→CoordSpace ι) (t D : ℝ) (ht : 0<t) (hD : 0≤D)
    (hB : Continuous B)
    (hpar : (∫ x in coordBoxSet I,‖B x‖)≤
      (t/(4*(2:ℝ)^(Fintype.card ι)))*Dyadic.mass I)
    (hvar : ∀ J≤I,Dyadic.IsCube J→
      (∫ x in J,‖B (WithLp.toLp 2 x)-Dyadic.boxMean J (fun y=>B (WithLp.toLp 2 y))‖^2)≤D*Dyadic.mass J) :
    (∫ x in coordBoxSet I∩{y|t<‖B y‖},‖B x‖^2) ≤
      (16/9:ℝ)*D*((t/(4*(2:ℝ)^(Fintype.card ι)))^2)⁻¹*(∫ x in coordBoxSet I,‖B x‖^2) := by
  let b := fun y : ι→ℝ=>B (WithLp.toLp 2 y)
  have hb : Continuous b := hB.comp (PiLp.continuous_toLp 2 (fun _ : ι=>ℝ))
  have hp := hpar
  rw [←coordBoxSet_integral I (fun x=>‖B x‖)] at hp
  have hh := Dyadic.cube_relative_tail I hI b t D ht hD hb.continuousOn hb.measurable hp hvar
  unfold b at hh
  rw [physical_cube_tail_integral I B t hB.measurable,
    coordBoxSet_integral I (fun x=>‖B x‖^2)] at hh
  exact hh

theorem weighted_displacement_from_cube (I : Box ι) (s r c η D : ℝ)
    (hr : 0<r) (hrs : r<s) (hw : ∀ i,I.upper i-I.lower i=2*s)
    (hI : Dyadic.IsCube I) (hc : 0<c) (hη : 0<η) (hD : 0≤D)
    (B : CoordSpace ι→CoordSpace ι) (DW : CoordSpace ι→ℝ)
    (hB : Continuous B) (hDW : Continuous DW)
    (hpar : (∫ x in coordBoxSet I,‖B x‖)≤
      ((4*c/3)/(4*(2:ℝ)^(Fintype.card ι)))*Dyadic.mass I)
    (hvar : ∀ J≤I,Dyadic.IsCube J→
      (∫ x in J,‖B (WithLp.toLp 2 x)-Dyadic.boxMean J (fun y=>B (WithLp.toLp 2 y))‖^2)≤D*Dyadic.mass J)
    (hpoint : ∀ x∈closedBall (cubeCenter I) r,
      DW x≤9*η*‖B x‖^2+9*(if 4*c/3<‖B x‖ then ‖B x‖^2 else 0)) :
    (∫ x in closedBall (cubeCenter I) r,DW x)≤
      9*(η+(16/9:ℝ)*D*(((4*c/3)/(4*(2:ℝ)^(Fintype.card ι)))^2)⁻¹)*
        (∫ x in coordBoxSet I,‖B x‖^2) := by
  let S := closedBall (cubeCenter I) r
  let Q := coordBoxSet I
  let T := {y|4*c/3<‖B y‖}
  let g := fun y=>‖B y‖^2
  let C := (16/9:ℝ)*D*(((4*c/3)/(4*(2:ℝ)^(Fintype.card ι)))^2)⁻¹
  have hSQ : S⊆Q := cube_inner_ball I s r hrs hw
  have hTm : MeasurableSet T := measurableSet_lt measurable_const hB.measurable.norm
  have hGI : IntegrableOn g Q volume := coordBoxSet_integrableOn I g (hB.norm.pow 2)
  have hDWI : IntegrableOn DW S volume := hDW.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h1 := weighted_tail_integral volume B DW S η c hη hc hB.measurable measurableSet_closedBall
    (hGI.mono_set hSQ) hDWI hpoint
  have h2 : (∫ x in S,g x)≤∫ x in Q,g x :=
    setIntegral_mono_set hGI (ae_of_all _ (fun x=>sq_nonneg _)) (Filter.Eventually.of_forall hSQ)
  have hTG : IntegrableOn g (Q∩T) volume := hGI.mono_set inter_subset_left
  have hST : S∩T⊆Q∩T := inter_subset_inter_left T hSQ
  have h3 : (∫ x in S∩T,g x)≤∫ x in Q∩T,g x :=
    setIntegral_mono_set hTG (ae_of_all _ (fun x=>sq_nonneg _)) (Filter.Eventually.of_forall hST)
  have h4 : (∫ x in Q∩T,g x)≤C*(∫ x in Q,g x) :=
    physical_cube_relative_tail I hI B (4*c/3) D (by positivity) hD hB hpar hvar
  change (∫ x in S,DW x)≤9*(η+C)*(∫ x in Q,g x)
  change (∫ x in S,DW x)≤9*η*(∫ x in S,g x)+9*(∫ x in S∩T,g x) at h1
  linarith [mul_le_mul_of_nonneg_left h2 hη.le]

end Brezis

