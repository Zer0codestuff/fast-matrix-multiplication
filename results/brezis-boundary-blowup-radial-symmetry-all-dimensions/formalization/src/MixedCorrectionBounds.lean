import PseudoCubeOscillation

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem corrected_high_entry_bound (z m : ι→ℝ) (A : ι→ι→ℝ) (ψ E : ℝ)
    (hψ : 0≤ψ) (hE : 0≤E) (hA : frob A≤4*E) (i j k : ι) :
    |ψ*((z i-m i)*A j k-(z j-m j)*A i k)|≤
      4*Real.sqrt (ψ*E)*Real.sqrt (ψ*sq (z-m)) := by
  let d := Real.sqrt (sq (z-m))
  let a := Real.sqrt (frob A)
  have hd : 0≤d := Real.sqrt_nonneg _
  have ha : 0≤a := Real.sqrt_nonneg _
  have h1 := mul_le_mul (component_abs_le_sqrt_sq (z-m) i) (entry_abs_le_sqrt_frob A j k)
    (abs_nonneg _) hd
  have h2 := mul_le_mul (component_abs_le_sqrt_sq (z-m) j) (entry_abs_le_sqrt_frob A i k)
    (abs_nonneg _) hd
  change |z i-m i| * |A j k|≤d*a at h1
  change |z j-m j| * |A i k|≤d*a at h2
  rw [←abs_mul] at h1 h2
  have hab : |(z i-m i)*A j k-(z j-m j)*A i k|≤2*d*a :=
    (abs_sub _ _).trans (by linarith)
  have hae : a≤2*Real.sqrt E := by
    apply (sq_le_sq₀ ha (by positivity)).mp
    rw [show a^2=frob A from Real.sq_sqrt (frob_nonneg A),mul_pow,Real.sq_sqrt hE]
    linarith
  rw [abs_mul,abs_of_nonneg hψ,Real.sqrt_mul hψ,Real.sqrt_mul hψ]
  have hψsq := Real.sq_sqrt hψ
  have hh := mul_le_mul_of_nonneg_left hab hψ
  have hh' := mul_le_mul_of_nonneg_left hae (show 0≤2*ψ*d by positivity)
  calc
    _ ≤ ψ*(2*d*a) := hh
    _ ≤ 4*ψ*Real.sqrt E*d := by nlinarith
    _ = _ := by
      change 4*ψ*Real.sqrt E*d=4*(Real.sqrt ψ*Real.sqrt E)*(Real.sqrt ψ*d)
      rw [show 4*(Real.sqrt ψ*Real.sqrt E)*(Real.sqrt ψ*d)=4*(Real.sqrt ψ)^2*Real.sqrt E*d by ring,hψsq]

/-- Middle correction bound on the region 2c<|Z|<3c, where the original
    pseudo-gradient already has nondegenerate derivative control. -/
theorem corrected_transition_entry_bound (z m : ι→ℝ) (A : ι→ι→ℝ)
    (c M χ χ' E : ℝ) (hc : 0<c) (hM : 0≤M) (hE : 0≤E)
    (hA : frob A≤4*E) (hχ : 0≤χ ∧ χ≤1)
    (hχ' : |χ'| *c^2≤M)
    (hz : Real.sqrt (sq z)≤3*c)
    (hm : Real.sqrt (sq m)≤2*Real.sqrt (sq (z-m))) (i j k : ι) :
    |(z i-m i)*A j k-(z j-m j)*A i k+
      χ*(m i*A j k-m j*A i k)+
      χ'*(2*∑ l,z l*A l k)*(m i*z j-m j*z i)|≤
        (12+144*(Fintype.card ι:ℝ)*M)*Real.sqrt E*Real.sqrt (sq (z-m)) := by
  let d := Real.sqrt (sq (z-m))
  let a := Real.sqrt (frob A)
  let N := (Fintype.card ι:ℝ)
  have hd : 0≤d := Real.sqrt_nonneg _
  have ha : 0≤a := Real.sqrt_nonneg _
  have hN : 0≤N := by dsimp [N]; positivity
  have hdij : ∀ i,|z i-m i|≤d := fun i=>component_abs_le_sqrt_sq (z-m) i
  have hz' : ∀ i,|z i|≤3*c := fun i=>(component_abs_le_sqrt_sq z i).trans hz
  have hm' : ∀ i,|m i|≤2*d := fun i=>(component_abs_le_sqrt_sq m i).trans hm
  have hA' : ∀ i j,|A i j|≤a := fun i j=>entry_abs_le_sqrt_frob A i j
  have hfirst : |(z i-m i)*A j k-(z j-m j)*A i k|≤2*d*a := by
    have h1 := mul_le_mul (hdij i) (hA' j k) (abs_nonneg _) hd
    have h2 := mul_le_mul (hdij j) (hA' i k) (abs_nonneg _) hd
    rw [←abs_mul] at h1 h2
    exact (abs_sub _ _).trans (by linarith)
  have hsecond : |χ*(m i*A j k-m j*A i k)|≤4*d*a := by
    have h1 := mul_le_mul (hm' i) (hA' j k) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (hm' j) (hA' i k) (abs_nonneg _) (by positivity)
    rw [←abs_mul] at h1 h2
    have hh : |m i*A j k-m j*A i k|≤4*d*a := (abs_sub _ _).trans (by linarith)
    rw [abs_mul,abs_of_nonneg hχ.1]
    calc
      _ ≤ 1*(4*d*a) := mul_le_mul hχ.2 hh (abs_nonneg _) zero_le_one
      _ = _ := by ring
  have hsum : |∑ l,z l*A l k|≤N*(3*c)*a :=
    dot_abs_bound_of_entries z (fun l=>A l k) (3*c) a (by positivity) ha hz' (fun l=>hA' l k)
  have hthird0 : |m i*z j-m j*z i|≤12*c*d := by
    have h1 := mul_le_mul (hm' i) (hz' j) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (hm' j) (hz' i) (abs_nonneg _) (by positivity)
    rw [←abs_mul] at h1 h2
    exact (abs_sub _ _).trans (by linarith)
  have hthird : |χ'*(2*∑ l,z l*A l k)*(m i*z j-m j*z i)|≤72*N*M*a*d := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤|χ'| *2)) hthird0
      (abs_nonneg _) (by positivity)
    have he : (|χ'| *2*(N*(3*c)*a))*(12*c*d)=72*N*(|χ'| *c^2)*a*d := by ring
    calc
      _ ≤ (|χ'| *2*(N*(3*c)*a))*(12*c*d) := by
        convert hh using 1 <;> ring
      _ = _ := he
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hχ' (show 0≤72*N*a*d by positivity)
        nlinarith
  have hab : |(z i-m i)*A j k-(z j-m j)*A i k+
      χ*(m i*A j k-m j*A i k)+χ'*(2*∑ l,z l*A l k)*(m i*z j-m j*z i)|≤
      (6+72*N*M)*a*d := by
    have h := abs_add_le ((z i-m i)*A j k-(z j-m j)*A i k+χ*(m i*A j k-m j*A i k))
      (χ'*(2*∑ l,z l*A l k)*(m i*z j-m j*z i))
    have h' := abs_add_le ((z i-m i)*A j k-(z j-m j)*A i k) (χ*(m i*A j k-m j*A i k))
    linarith
  have hae : a≤2*Real.sqrt E := by
    apply (sq_le_sq₀ ha (by positivity)).mp
    rw [show a^2=frob A from Real.sq_sqrt (frob_nonneg A),mul_pow,Real.sq_sqrt hE]
    linarith
  have h := mul_le_mul_of_nonneg_right hae (show 0≤(6+72*N*M)*d by positivity)
  exact hab.trans (by dsimp [N,d] at *; nlinarith)

end Brezis.Algebra
