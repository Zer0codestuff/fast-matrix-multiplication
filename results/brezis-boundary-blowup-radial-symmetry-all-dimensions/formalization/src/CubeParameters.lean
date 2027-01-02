import PhysicalCubeIteration

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis
set_option maxHeartbeats 600000

/-- Scalar choices are independent of cube scale. This is the quantitative
    smallness needed to apply the actual contraction uniformly at every
    nondegenerate mean. -/
theorem uniform_cube_contraction_parameters (N : ℕ) (hN : 0<N)
    (c M K L C b : ℝ) (hc : 0<c) (hM : 0<M) (hK : 0<K)
    (hL : 0≤L) (hC : 0≤C) (hb : 0<b) :
    ∃ θ η δ : ℝ,0<θ ∧ θ<1 ∧ (N:ℝ)*θ≤1/16 ∧ 0<η ∧ η≤1 ∧ 0<δ ∧
      ∀ ε D e : ℝ,0≤ε→ε≤δ→0≤D→D≤δ→0≤e→e^2≤D→
      (ε/(2*(c/2)^2)≤1/2 ∧
        (N:ℝ)^2*((N:ℝ)+2)*(ε/(2*(c/2)^2))*(1+(N:ℝ)*(8/3)*M)≤η/2) ∧
      e≤((4*(c/2)/3)/(4*(2:ℝ)^N)) ∧
      (let T := cubeTailCoefficient c D N
       let E := (ε/(2*c^2))^2*(1+T)+(η+T)
       let A := cubeRepairConstant N M K L
       let Q := cubeOscillationConstant N C b
       4*(T+A*E)*(θ^N)⁻¹+2*Q*θ^2≤1/4) := by
  let A := cubeRepairConstant N M K L
  let Q := cubeOscillationConstant N C b
  let θ := min (1/(16*(N:ℝ))) (1/(16*(1+Q)))
  let η := min 1 (θ^N/(128*(1+A)))
  let ℓ := (4*(c/2)/3)/(4*(2:ℝ)^N)
  let W := (16/9:ℝ)*(ℓ^2)⁻¹
  let U := (N:ℝ)^2*((N:ℝ)+2)*(2*(c/2)^2)⁻¹*(1+(N:ℝ)*(8/3)*M)
  let δ := min (ℓ^2) (min (η/(1+W)) (min (η/(2*(1+U))) (min ((c/2)^2) (2*c^2*η))))
  have hAn : 0≤A := by dsimp [A,cubeRepairConstant]; positivity
  have hQn : 0≤Q := by dsimp [Q,cubeOscillationConstant]; positivity
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast hN
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hθa : θ≤1/(16*(N:ℝ)) := min_le_left _ _
  have hθb : θ≤1/(16*(1+Q)) := min_le_right _ _
  have hθN : (N:ℝ)*θ≤1/16 := by
    have hh := (le_div_iff₀ (by positivity : 0<16*(N:ℝ))).mp hθa
    nlinarith
  have hθ1 : θ<1 := by nlinarith [mul_le_mul_of_nonneg_right hN1 hθ.le]
  have hη : 0<η := by dsimp [η]; positivity
  have hη1 : η≤1 := min_le_left _ _
  have hηa : η≤θ^N/(128*(1+A)) := min_le_right _ _
  have hℓ : 0<ℓ := by dsimp [ℓ]; positivity
  have hW : 0≤W := by dsimp [W]; positivity
  have hU : 0≤U := by dsimp [U]; positivity
  have hδ : 0<δ := by dsimp [δ]; positivity
  refine ⟨θ,η,δ,hθ,hθ1,hθN,hη,hη1,hδ,?_⟩
  intro ε D e hε hεδ hD hDδ he heD
  have hδℓ : δ≤ℓ^2 := min_le_left _ _
  have hδW : δ≤η/(1+W) := (min_le_right _ _).trans (min_le_left _ _)
  have hδU : δ≤η/(2*(1+U)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδc : δ≤(c/2)^2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hδκ : δ≤2*c^2*η := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall1 : ε/(2*(c/2)^2)≤1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [hεδ.trans hδc]
  have hsmall2 : (N:ℝ)^2*((N:ℝ)+2)*(ε/(2*(c/2)^2))*(1+(N:ℝ)*(8/3)*M)≤η/2 := by
    have h := (le_div_iff₀ (by positivity : 0<2*(1+U))).mp (hεδ.trans hδU)
    have heq : (N:ℝ)^2*((N:ℝ)+2)*(ε/(2*(c/2)^2))*(1+(N:ℝ)*(8/3)*M)=U*ε := by
      unfold U
      rw [div_eq_mul_inv]
      ring
    rw [heq]
    nlinarith
  have heℓ : e≤ℓ := (sq_le_sq₀ he hℓ.le).mp (heD.trans (hDδ.trans hδℓ))
  refine ⟨⟨hsmall1,hsmall2⟩,heℓ,?_⟩
  dsimp only
  let T := cubeTailCoefficient c D N
  let κ := ε/(2*c^2)
  let E := κ^2*(1+T)+(η+T)
  have hT : T=W*D := by unfold T cubeTailCoefficient W ℓ; ring
  have hTn : 0≤T := by rw [hT]; positivity
  have hTη : T≤η := by
    rw [hT]
    have h := (le_div_iff₀ (by positivity : 0<1+W)).mp (hDδ.trans hδW)
    nlinarith
  have hκ : 0≤κ := by dsimp [κ]; positivity
  have hκη : κ≤η := by
    unfold κ
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [hεδ.trans hδκ]
  have hκ2 : κ^2≤η := by nlinarith [mul_le_mul_of_nonneg_left (hκη.trans hη1) hκ]
  have hE : E≤4*η := by
    unfold E
    have h := mul_le_mul hκ2 (show 1+T≤2 by linarith) (by positivity : 0≤1+T) hη.le
    linarith
  have hTA : T+A*E≤4*(1+A)*η := by
    calc
      _ ≤ η+A*(4*η) := add_le_add hTη (mul_le_mul_of_nonneg_left hE hAn)
      _ ≤ _ := by nlinarith only [hη.le]
  have hηscale := (le_div_iff₀ (by positivity : 0<128*(1+A))).mp hηa
  have hmain : 4*(T+A*E)*(θ^N)⁻¹≤1/8 := by
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (pow_pos hθ N)).mpr
    calc
      4*(T+A*E) ≤ 4*(4*(1+A)*η) := mul_le_mul_of_nonneg_left hTA (by norm_num)
      _ ≤ (1/8)*θ^N := by nlinarith only [hηscale]
  -- The explicit radius choice also controls the smooth oscillation term.
  have hθQ := (le_div_iff₀ (by positivity : 0<16*(1+Q))).mp hθb
  have hθ16 : θ≤1/16 := by nlinarith only [hθQ,mul_nonneg hQn hθ.le]
  have hθQ' : Q*θ≤1/16 := by nlinarith only [hθQ,hθ.le]
  have hosc : 2*Q*θ^2≤1/8 := by
    nlinarith only [mul_le_mul_of_nonneg_right hθQ' hθ.le,hθ16]
  exact (add_le_add hmain hosc).trans_eq (by norm_num)

end Brezis

