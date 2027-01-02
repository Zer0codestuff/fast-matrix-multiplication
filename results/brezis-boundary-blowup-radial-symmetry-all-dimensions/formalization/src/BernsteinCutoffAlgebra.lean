import BernsteinContact

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

noncomputable def pressureScore (P η v : ℝ) : ℝ :=
  (max 0 P*η^2)^4/v

theorem pressureScore_nonneg (P η v : ℝ) (hv : 0<v) : 0≤pressureScore P η v := by
  unfold pressureScore
  positivity

theorem pressureScore_zero (P η v : ℝ) (h : P≤0 ∨ η=0) :
    pressureScore P η v=0 := by
  unfold pressureScore
  rcases h with hp|he
  · rw [max_eq_left hp]
    simp
  · simp [he]

/-- Fourth powers avoid arbitrary real exponent issues while selecting the
    exact same positive-pressure logarithmic maximizer. -/
theorem pressureScore_log (P η v : ℝ) (hP : 0<P) (hη : 0<η) (hv : 0<v) :
    Real.log (pressureScore P η v)=4*Real.log P+8*Real.log η-Real.log v := by
  unfold pressureScore
  rw [max_eq_right hP.le,Real.log_div (by positivity) hv.ne',Real.log_pow,
    Real.log_mul hP.ne' (by positivity),Real.log_pow]
  norm_num
  ring

theorem pressureScore_contact_constant (P η v : ℝ) (hP : 0<P) :
    Real.exp (Real.log P-Real.log v/4+2*Real.log η+Real.log v/4-2*Real.log η)=P := by
  rw [show Real.log P-Real.log v/4+2*Real.log η+Real.log v/4-2*Real.log η=Real.log P by ring,
    Real.exp_log hP]

theorem pressureScore_upper (P E V P₀ E₀ V₀ : ℝ)
    (hP₀ : 0<P₀) (hE : 0<E) (hV : 0<V) (hE₀ : 0<E₀) (hV₀ : 0<V₀)
    (h : pressureScore P E V≤pressureScore P₀ E₀ V₀) :
    P≤Real.exp (Real.log P₀-Real.log V₀/4+2*Real.log E₀+Real.log V/4-2*Real.log E) := by
  by_cases hp : P≤0
  · exact hp.trans (Real.exp_pos _).le
  have hp0 : 0<P := lt_of_not_ge hp
  have h1 : 0<pressureScore P E V := by unfold pressureScore; rw [max_eq_right hp0.le]; positivity
  have h2 : 0<pressureScore P₀ E₀ V₀ := by unfold pressureScore; rw [max_eq_right hP₀.le]; positivity
  have hlog := (Real.log_le_log_iff h1 h2).mpr h
  rw [pressureScore_log P E V hp0 hE hV,pressureScore_log P₀ E₀ V₀ hP₀ hE₀ hV₀] at hlog
  rw [←Real.exp_log hp0]
  exact Real.exp_le_exp.mpr (by linarith)

theorem pressureScore_compare (P E V P₀ E₀ V₀ : ℝ)
    (hP : 0≤P) (hP₀ : 0≤P₀) (hV : 0<V) (hV₀ : 0<V₀)
    (hVratio : V≤2*V₀) (h : pressureScore P E V≤pressureScore P₀ E₀ V₀) :
    P*E^2≤2*(P₀*E₀^2) := by
  let A := P*E^2
  let B := P₀*E₀^2
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have h1 : A^4≤2*B^4 := by
    unfold pressureScore at h
    rw [max_eq_right hP,max_eq_right hP₀] at h
    change A^4/V≤B^4/V₀ at h
    have hh := (div_le_div_iff₀ hV hV₀).mp h
    apply (le_of_mul_le_mul_right ?_ hV₀)
    calc
      A^4*V₀ ≤ B^4*V := hh
      _ ≤ B^4*(2*V₀) := mul_le_mul_of_nonneg_left hVratio (by positivity)
      _ = (2*B^4)*V₀ := by ring
  change A≤2*B
  have hh : A^4≤(2*B)^4 := by nlinarith [show 0≤B^4 by positivity]
  exact (pow_le_pow_iff_left₀ hA (by positivity) (by norm_num : (4:ℕ)≠0)).mp hh

end Brezis
