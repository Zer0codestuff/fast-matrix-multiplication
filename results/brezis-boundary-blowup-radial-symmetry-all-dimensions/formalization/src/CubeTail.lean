import BoxTail

open MeasureTheory Set Finset Filter Function
open scoped BigOperators Topology
namespace Brezis.Dyadic

open BoxIntegral
variable {ι : Type*} [Fintype ι]

def IsCube (I : Box ι) : Prop :=
  ∀ i j,I.upper i-I.lower i=I.upper j-I.lower j

theorem split_isCube (I : Box ι) (hI : IsCube I) (s : Set ι) :
    IsCube (I.splitCenterBox s) := by
  intro i j
  rw [Box.upper_sub_lower_splitCenterBox,Box.upper_sub_lower_splitCenterBox,hI i j]

theorem finite_cube_stopping (I : Box ι) (hI : IsCube I) (D : ℕ) (P : Box ι → Prop)
    (E B : Box ι → ℝ) (C : ℝ)
    (hE : ∀ J ≤ I, IsCube J → E J = ∑ s : Set ι, E (J.splitCenterBox s))
    (hB : ∀ J ≤ I, IsCube J → B J = ∑ s : Set ι, B (J.splitCenterBox s))
    (hstop : ∀ J ≤ I, IsCube J → P J → ∀ s, ¬ P (J.splitCenterBox s) →
       E (J.splitCenterBox s) ≤ C*B (J.splitCenterBox s))
    (hleaf : ∀ J ≤ I, IsCube J → (∀ i, J.upper i - J.lower i ≤ (I.upper i - I.lower i)/2^D) →
       P J → E J ≤ C*B J) (hroot : P I) : E I ≤ C*B I := by
  have h : ∀ (k : ℕ) (J : Box ι), J ≤ I → IsCube J →
      (∀ i, (J.upper i-J.lower i)/(2:ℝ)^k ≤ (I.upper i-I.lower i)/2^D) →
      P J → E J ≤ C*B J := by
    intro k
    induction k with
    | zero =>
        intro J hJI hJ hw hP
        exact hleaf J hJI hJ (by simpa using hw) hP
    | succ k ih =>
        intro J hJI hJ hw hP
        rw [hE J hJI hJ, hB J hJI hJ, mul_sum]
        apply sum_le_sum
        intro s hs
        by_cases hp : P (J.splitCenterBox s)
        · apply ih (J.splitCenterBox s) ((J.splitCenterBox_le s).trans hJI) (split_isCube J hJ s) _ hp
          intro i
          rw [Box.upper_sub_lower_splitCenterBox, div_div]
          simpa [pow_succ, mul_comm] using hw i
        · exact hstop J hJI hJ hP s hp
  exact h D I le_rfl hI (fun _ => le_rfl) hroot


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

theorem cube_relative_tail (I : Box ι) (hI : IsCube I) (b : (ι → ℝ) → E) (t D : ℝ)
    (ht : 0 < t) (hD : 0 ≤ D) (hcont : ContinuousOn b (Box.Icc I)) (hmeas : Measurable b)
    (hpar : (∫ x in I, ‖b x‖) ≤ (t/(4*(2:ℝ)^(Fintype.card ι)))*mass I)
    (hvar : ∀ J ≤ I, IsCube J → (∫ x in J, ‖b x-boxMean J b‖^2) ≤ D*mass J) :
    (∫ x in (I : Set (ι → ℝ)) ∩ {x | t < ‖b x‖}, ‖b x‖^2) ≤
      (16/9:ℝ)*D*((t/(4*(2:ℝ)^(Fintype.card ι)))^2)⁻¹*(∫ x in I, ‖b x‖^2) := by
  classical
  let ell : ℝ := t/(4*(2:ℝ)^(Fintype.card ι))
  have hell : 0 < ell := by dsimp [ell]; positivity
  have hcap : ell < t/2 := by
    dsimp [ell]
    have hp : (1:ℝ) ≤ 2^(Fintype.card ι) := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  let C := (16/9:ℝ)*D*(ell^2)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let T : Set (ι → ℝ) := {x | t < ‖b x‖}
  have hTm : MeasurableSet T := measurableSet_lt measurable_const hmeas.norm
  let f : (ι → ℝ) → ℝ := T.indicator (fun x => ‖b x‖^2)
  have hb : ∀ J ≤ I, IntegrableOn (fun x => ‖b x‖) J volume := by
    intro J hj
    exact ((hcont.mono (Box.le_iff_Icc.mp hj)).norm.integrableOn_compact J.isCompact_Icc).mono_set Box.coe_subset_Icc
  have hbs : ∀ J ≤ I, IntegrableOn (fun x => ‖b x‖^2) J volume := by
    intro J hj
    exact ((hcont.mono (Box.le_iff_Icc.mp hj)).norm.pow 2 |>.integrableOn_compact J.isCompact_Icc).mono_set Box.coe_subset_Icc
  have hbc : ∀ J ≤ I, IntegrableOn (fun x => ‖b x-boxMean J b‖^2) J volume := by
    intro J hj
    exact (((hcont.mono (Box.le_iff_Icc.mp hj)).sub continuousOn_const).norm.pow 2 |>.integrableOn_compact J.isCompact_Icc).mono_set Box.coe_subset_Icc
  have hfi : ∀ J ≤ I, IntegrableOn f J volume := by
    intro J hj
    exact (hbs J hj).indicator hTm
  have hE : ∀ J : Box ι, (∫ x in J, f x) = ∫ x in (J : Set (ι → ℝ)) ∩ T, ‖b x‖^2 := by
    intro J
    change (∫ x in J, T.indicator (fun x => ‖b x‖^2) x) = _
    rw [integral_indicator hTm, Measure.restrict_restrict hTm, Set.inter_comm]
  let P := fun J : Box ι => (∫ x in J, ‖b x‖) ≤ ell*mass J
  obtain ⟨k, hsmall⟩ := small_box_average I b t ht hcont
  have hstop : ∀ J ≤ I, IsCube J → P J → ∀ s, ¬ P (J.splitCenterBox s) →
      (∫ x in J.splitCenterBox s, f x) ≤ C*(∫ x in J.splitCenterBox s, ‖b x‖^2) := by
    intro J hJI hJ hP s hbad
    let K := J.splitCenterBox s
    have hKI : K ≤ I := (J.splitCenterBox_le s).trans hJI
    have hma : (∫ x in K, ‖b x‖) ≤ t/4*mass K := by
      have hch := child_average_bound J s b ell (hb J hJI) hP
      have heq : (2:ℝ)^(Fintype.card ι)*ell = t/4 := by
        dsimp [ell]
        field_simp
      simpa only [heq] using hch
    have hm := box_mean_bound K b (t/4) hma
    have hmass := stopping_mass_bound volume (K : Set (ι → ℝ)) b ell hell
      (K.measure_coe_lt_top volume).ne (hb K hKI) (hbs K hKI) (le_of_lt (lt_of_not_ge hbad))
    rw [hE K]
    calc
      _ ≤ (16/9:ℝ)*(∫ x in K, ‖b x-boxMean K b‖^2) :=
        cell_tail_energy volume (K : Set (ι → ℝ)) b (boxMean K b) t K.measurableSet_coe hTm hm (hbs K hKI) (hbc K hKI)
      _ ≤ (16/9:ℝ)*(D*mass K) := mul_le_mul_of_nonneg_left (hvar K hKI (split_isCube J hJ s)) (by norm_num)
      _ ≤ (16/9:ℝ)*(D*((ell^2)⁻¹*(∫ x in K, ‖b x‖^2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hD) (by norm_num)
      _ = _ := by dsimp [C]; ring
  have hleaf : ∀ J ≤ I, IsCube J → (∀ i, J.upper i-J.lower i ≤ (I.upper i-I.lower i)/(2:ℝ)^k) →
      P J → (∫ x in J, f x) ≤ C*(∫ x in J, ‖b x‖^2) := by
    intro J hJI hJ hw hp
    have noT : ∀ x ∈ J, x ∉ T := by
      intro x hx hxt
      have ha := hsmall J hJI hw ⟨x,hx,hxt⟩
      have hm := mass_pos J
      dsimp [P] at hp
      nlinarith
    have hzero : (∫ x in J, f x) = 0 := by
      rw [hE J]
      have he : (J : Set (ι → ℝ)) ∩ T = ∅ := by
        exact Set.eq_empty_iff_forall_notMem.2 (fun x hx => noT x hx.1 hx.2)
      rw [he, setIntegral_empty]
    rw [hzero]
    exact mul_nonneg hC (integral_nonneg (fun _ => sq_nonneg _))
  have hfinal := finite_cube_stopping I hI k P (fun J => ∫ x in J, f x)
    (fun J => ∫ x in J, ‖b x‖^2) C
    (fun J hj _ => integral_split J f (hfi J hj))
    (fun J hj _ => integral_split J _ (hbs J hj)) hstop hleaf hpar
  rw [hE I] at hfinal
  exact hfinal


end Brezis.Dyadic
