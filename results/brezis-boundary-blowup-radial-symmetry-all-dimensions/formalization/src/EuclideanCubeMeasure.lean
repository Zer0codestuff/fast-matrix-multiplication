import PhysicalOscillation
import CubeTail

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral

abbrev CoordSpace (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

noncomputable def cubeCenter (I : Box ι) : CoordSpace ι :=
  WithLp.toLp 2 (fun i=>(I.lower i+I.upper i)/2)

noncomputable def coordBoxSet (I : Box ι) : Set (CoordSpace ι) :=
  (MeasurableEquiv.toLp 2 (ι→ℝ)).symm ⁻¹' (I : Set (ι→ℝ))

theorem coordBoxSet_measurable (I : Box ι) : MeasurableSet (coordBoxSet I) :=
  (MeasurableEquiv.toLp 2 (ι→ℝ)).symm.measurable I.measurableSet_coe

theorem cube_mass_width (I : Box ι) (s : ℝ)
    (hs : ∀ i,I.upper i-I.lower i=2*s) :
    Dyadic.mass I=(2*s)^(Fintype.card ι) := by
  unfold Dyadic.mass
  rw [Measure.real_def,Box.volume_apply']
  simp_rw [hs]
  simp

/-- The actual half-open coordinate cube lies in a genuine Euclidean
    ball of radius n times its half-width. The dimension constant is
    deliberately loose, and sufficient for all-scale oscillation. -/
theorem coordBoxSet_subset_ball (I : Box ι) (s : ℝ) (hs : 0<s)
    (hwidth : ∀ i,I.upper i-I.lower i=2*s) :
    coordBoxSet I⊆closedBall (cubeCenter I) ((Fintype.card ι:ℝ)*s) := by
  intro x hx
  have hx' : WithLp.ofLp x∈(I : Set (ι→ℝ)) := hx
  have hcoord : ∀ i,|(x-cubeCenter I) i|≤s := by
    intro i
    have hh : x i∈Set.Ioc (I.lower i) (I.upper i) := hx' i
    change |x i-(I.lower i+I.upper i)/2|≤s
    rw [abs_le]
    constructor <;> linarith [hh.1,hh.2,hwidth i]
  have hN : 0<(Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have hsq : ‖x-cubeCenter I‖^2≤(Fintype.card ι:ℝ)*s^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : ι,s^2 := Finset.sum_le_sum (fun i _=>by
        have h := sq_le_sq₀ (abs_nonneg ((x-cubeCenter I) i)) hs.le |>.mpr (hcoord i)
        rwa [sq_abs] at h)
      _ = _ := by simp
  have hN1 : 1≤(Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : ‖x-cubeCenter I‖^2≤((Fintype.card ι:ℝ)*s)^2 := by
    have h := mul_le_mul_of_nonneg_right (show (Fintype.card ι:ℝ)≤(Fintype.card ι:ℝ)^2 by nlinarith) (sq_nonneg s)
    nlinarith
  rw [mem_closedBall,dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hn

theorem coordBoxSet_integral (I : Box ι) (g : CoordSpace ι→ℝ) :
    (∫ x in I,g (WithLp.toLp 2 x))=∫ x in coordBoxSet I,g x := by
  let e := MeasurableEquiv.toLp 2 (ι→ℝ)
  have he := setIntegral_map_equiv (μ:=volume) e g (coordBoxSet I)
  have hm : Measure.map (⇑e) volume=volume := (PiLp.volume_preserving_toLp ι).map_eq
  rw [hm] at he
  have hpre : e ⁻¹' coordBoxSet I=(I : Set (ι→ℝ)) := by ext x; simp [coordBoxSet,e]
  rw [hpre] at he
  exact he.symm

/-- Physical-ball energy gives the corresponding normalized cube energy
    with a dimension-only constant, by literal Euclidean measure change. -/
theorem cube_energy_from_ball (I : Box ι) (s τ : ℝ) (hs : 0<s)
    (hwidth : ∀ i,I.upper i-I.lower i=2*s) (g : CoordSpace ι→ℝ)
    (hg : IntegrableOn g (closedBall (cubeCenter I) ((Fintype.card ι:ℝ)*s)) volume)
    (hn : ∀ x,0≤g x)
    (hE : (∫ x in closedBall (cubeCenter I) ((Fintype.card ι:ℝ)*s),g x)
      ≤((Fintype.card ι:ℝ)*s)^(Fintype.card ι)*τ) :
    (∫ x in I,g (WithLp.toLp 2 x))≤
      ((Fintype.card ι:ℝ)/2)^(Fintype.card ι)*τ*Dyadic.mass I := by
  rw [coordBoxSet_integral I g]
  have hsub := coordBoxSet_subset_ball I s hs hwidth
  apply (setIntegral_mono_set hg (ae_of_all _ hn) (Filter.Eventually.of_forall hsub)).trans (hE.trans_eq ?_)
  rw [cube_mass_width I s hwidth,mul_pow,div_pow,mul_pow]
  have ht : (2:ℝ)^(Fintype.card ι)≠0 := by positivity
  field_simp [ht]

end Brezis
