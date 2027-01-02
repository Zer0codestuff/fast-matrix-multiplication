import BrezisPrelude

open Finset BigOperators
namespace Brezis.Algebra

variable {ι : Type*} [Fintype ι]

def dot (a b : ι → ℝ) : ℝ := ∑ i, a i * b i
def sq (a : ι → ℝ) : ℝ := dot a a
def frob (A : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, (A i j)^2

theorem dot_comm (a b : ι → ℝ) : dot a b = dot b a := by
  unfold dot
  apply sum_congr rfl
  intro i hi
  ring

theorem sq_nonneg (a : ι → ℝ) : 0 ≤ sq a := by
  unfold sq dot
  exact sum_nonneg (fun i _ => mul_self_nonneg (a i))

theorem frob_nonneg (A : ι → ι → ℝ) : 0 ≤ frob A := by
  unfold frob
  exact sum_nonneg (fun i _ => sum_nonneg (fun j _ => _root_.sq_nonneg (A i j)))

theorem outer_mul (a b c d : ι → ℝ) :
    ∑ i, ∑ j, ((a i * b j) * (c i * d j)) = dot a c * dot b d := by
  calc
    _ = ∑ i, ∑ j, (a i * c i) * (b j * d j) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      ring
    _ = ∑ i, (a i * c i) * (∑ j, b j * d j) := by
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
    _ = _ := by rw [dot, dot, sum_mul]

/-- The squared wedge, with both orientations counted, is the elementary dot-product identity. -/
theorem wedge_sq (n b : ι → ℝ) :
    ∑ i, ∑ j, (n i * b j - b i * n j)^2 =
      2 * (sq n * sq b - (dot n b)^2) := by
  calc
    _ = ∑ i, ∑ j, ((n i * b j) * (n i * b j) + (b i * n j) * (b i * n j) -
      2 * ((n i * b j) * (b i * n j))) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, outer_mul, sq, dot_comm b n]
      ring

/-- With n a unit vector and every derivative column tangent to it, the two squared terms are orthogonal. -/
theorem orthogonal_frob (n b : ι → ℝ) (g : ℝ) (L : ι → ι → ℝ)
    (hn : sq n = 1) (hL : ∀ j, dot n (fun i => L i j) = 0) :
    frob (fun i j => n i * b j + g * L i j) = sq b + g^2 * frob L := by
  unfold frob
  rw [sum_comm (f := fun i j => (n i * b j + g * L i j)^2)]
  calc
    _ = ∑ j, ∑ i, ((n i * n i) * (b j * b j) +
            2 * g * b j * (n i * L i j) + g^2 * (L i j)^2) := by
        apply sum_congr rfl
        intro j hj
        apply sum_congr rfl
        intro i hi
        ring
    _ = ∑ j, ((∑ i, n i * n i) * (b j * b j) +
            2 * g * b j * (∑ i, n i * L i j) + g^2 * (∑ i, (L i j)^2)) := by
      apply sum_congr rfl
      intro j hj
      simp only [sum_add_distrib, sum_mul, mul_sum]
    _ = ∑ j, (b j * b j + g^2 * (∑ i, (L i j)^2)) := by
      have hn' : (∑ i, n i * n i) = 1 := hn
      apply sum_congr rfl
      intro j hj
      have hL' : (∑ i, n i * L i j) = 0 := hL j
      rw [hn', hL']
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_comm (f := fun j i => (L i j)^2)]
      rfl

/-- The diagonal trace and the curl sum with unordered pairs counted once. -/
def tr (A : ι → ι → ℝ) : ℝ := ∑ i, A i i

noncomputable def curlEnergy (A : ι → ι → ℝ) : ℝ := (∑ i, ∑ j, (A j i - A i j)^2) / 2

noncomputable def compensatedEnergy (A : ι → ι → ℝ) : ℝ := frob A - (tr A)^2 - curlEnergy A

/-- The exact dimension-free identity (4), for the differential jet with unit direction,
    tangential direction derivatives, and the div/curl coefficient k. -/
theorem compensated_energy (n b : ι → ℝ) (g k : ℝ) (L A : ι → ι → ℝ)
    (hn : sq n = 1) (hL : ∀ j, dot n (fun i => L i j) = 0)
    (hA : ∀ i j, A i j = n i * b j + g * L i j)
    (htr : tr A = k * dot n b)
    (hc : ∀ i j, A j i - A i j = k * (b i * n j - b j * n i)) :
    compensatedEnergy A = (1 - k^2) * sq b + g^2 * frob L := by
  have he : frob A = sq b + g^2 * frob L := by
    have heq : A = fun i j => n i * b j + g * L i j := by
      funext i j
      exact hA i j
    rw [heq]
    exact orthogonal_frob n b g L hn hL
  have hc' : curlEnergy A = k^2 * (sq b - (dot n b)^2) := by
    unfold curlEnergy
    calc
      _ = (∑ i, ∑ j, k^2 * (n i * b j - b i * n j)^2) / 2 := by
        congr 1
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        rw [hc]
        ring
      _ = _ := by
        simp only [← mul_sum, wedge_sq, hn, one_mul]
        ring
  unfold compensatedEnergy
  rw [he, htr, hc']
  ring

/-- Nonnegativity and the precise nondegenerate derivative control. -/
theorem compensated_energy_nonneg (n b : ι → ℝ) (g k : ℝ) (L A : ι → ι → ℝ)
    (hn : sq n = 1) (hL : ∀ j, dot n (fun i => L i j) = 0)
    (hA : ∀ i j, A i j = n i * b j + g * L i j)
    (htr : tr A = k * dot n b)
    (hc : ∀ i j, A j i - A i j = k * (b i * n j - b j * n i))
    (hk : k^2 ≤ 1) : 0 ≤ compensatedEnergy A := by
  rw [compensated_energy n b g k L A hn hL hA htr hc]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg b))
    (mul_nonneg (_root_.sq_nonneg g) (frob_nonneg L))

theorem compensated_energy_lower (n b : ι → ℝ) (g k : ℝ) (L A : ι → ι → ℝ)
    (hn : sq n = 1) (hL : ∀ j, dot n (fun i => L i j) = 0)
    (hA : ∀ i j, A i j = n i * b j + g * L i j)
    (htr : tr A = k * dot n b)
    (hc : ∀ i j, A j i - A i j = k * (b i * n j - b j * n i)) :
    (1 - k^2) * frob A ≤ compensatedEnergy A := by
  have he : frob A = sq b + g^2 * frob L := by
    have heq : A = fun i j => n i * b j + g * L i j := by
      funext i j
      exact hA i j
    rw [heq]
    exact orthogonal_frob n b g L hn hL
  rw [compensated_energy n b g k L A hn hL hA htr hc, he]
  have h : 0 ≤ k^2 * (g^2 * frob L) :=
    mul_nonneg (_root_.sq_nonneg k) (mul_nonneg (_root_.sq_nonneg g) (frob_nonneg L))
  nlinarith

/-- Squared norm of a vector difference, in the coordinates used by the pressure identity. -/
theorem sq_sub_smul (b n : ι → ℝ) (f : ℝ) :
    sq (fun i => b i - f * n i) = sq b - 2 * f * dot n b + f^2 * sq n := by
  unfold sq dot
  calc
    _ = ∑ i, (b i * b i - (2*f) * (n i*b i) + f^2*(n i*n i)) := by
      apply sum_congr rfl
      intro i hi
      ring
    _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]

/-- Exact pressure Laplacian algebra (1) after the ordinary chain rule. -/
theorem pressure_algebra (n b : ι → ℝ) (q f : ℝ) (L H : ι → ι → ℝ)
    (hq : q ≠ 0) (hn : sq n = 1) (hL : ∀ j, dot n (fun i => L i j) = 0)
    (hH : ∀ i j, H i j = n i * b j + q * L i j) :
    let w : ι → ℝ := fun i => 2 * q * (b i - f * n i)
    2 * frob H - 2*f^2 = sq w/(2*q^2) + (2*f/q)*dot n w + 2*q^2*frob L := by
  dsimp
  have he : frob H = sq b + q^2 * frob L := by
    have heq : H = fun i j => n i * b j + q * L i j := by
      funext i j
      exact hH i j
    rw [heq]
    exact orthogonal_frob n b q L hn hL
  have wsq : sq (fun i => 2*q*(b i - f*n i)) =
      (2*q)^2 * sq (fun i => b i - f*n i) := by
    unfold sq dot
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  have wd : dot n (fun i => 2*q*(b i - f*n i)) =
      2*q*(dot n b - f*sq n) := by
    unfold sq dot
    calc
      _ = ∑ i, 2*q*(n i*b i - f*(n i*n i)) := by
        apply sum_congr rfl
        intro i hi
        ring
      _ = (2*q)*(∑ i, (n i*b i - f*(n i*n i))) := by rw [mul_sum]
      _ = _ := by rw [sum_sub_distrib, ← mul_sum]
  rw [he, wsq, wd, sq_sub_smul, hn]
  field_simp [hq]
  ring

/-- The radial pressure derivative c and the Hessian symmetry imply the exact
    div/curl coefficient for every differentiable radial target truncation g(a). -/
noncomputable def targetDerivative (n c : ι → ℝ) (g h : ℝ) (L : ι → ι → ℝ) :
    ι → ι → ℝ := fun i j => n i * (h * c j) + g * L i j

theorem radial_cutoff_div_curl (n b c : ι → ℝ) (q a g h f : ℝ) (L H : ι → ι → ℝ)
    (hq : q ≠ 0) (ha : a ≠ 0) (hh : h ≠ 0) (hn : sq n = 1)
    (hH : ∀ i j, H i j = n i * b j + q * L i j)
    (hsym : ∀ i j, H j i = H i j) (htr : tr H = f)
    (hc : ∀ i, c i = q/a*(b i - f*n i)) :
    let k := 1 - g*a/(h*q^2)
    let A := targetDerivative n c g h L
    tr A = k * dot n (fun i => h*c i) ∧
      ∀ i j, A j i - A i j = k * ((h*c i)*n j - (h*c j)*n i) := by
  dsimp
  have hn' : (∑ i, n i * n i) = 1 := hn
  have htrace : f = dot n b + q * tr L := by
    rw [← htr]
    unfold tr dot
    simp_rw [hH, sum_add_distrib, ← mul_sum]
  have hdot : dot n c = (q/a)*(dot n b-f) := by
    unfold dot
    calc
      _ = ∑ i, (q/a)*(n i*b i - f*(n i*n i)) := by
        apply sum_congr rfl
        intro i hi
        rw [hc]
        ring
      _ = _ := by
        rw [← mul_sum, sum_sub_distrib, ← mul_sum, hn']
        ring
  have htraceA : tr (targetDerivative n c g h L) = h*dot n c + g*tr L := by
    unfold tr targetDerivative dot
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  have hdotA : dot n (fun i => h*c i) = h*dot n c := by
    unfold dot
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  constructor
  · rw [htraceA, hdotA, hdot]
    have ht : tr L = (f-dot n b)/q := by
      apply (eq_div_iff hq).2
      linarith
    rw [ht]
    field_simp [hq,ha,hh]
    ring
  · intro i j
    have hs := hsym i j
    rw [hH, hH] at hs
    have hLcurl : L j i - L i j = (n i*b j - n j*b i)/q := by
      apply (eq_div_iff hq).2
      linarith
    unfold targetDerivative
    calc
      _ = n j*(h*c i)-n i*(h*c j)+g*(L j i-L i j) := by ring
      _ = _ := by
        rw [hLcurl, hc i, hc j]
        field_simp [hq,ha,hh]
        ring

/-- The target primitive correction kills the potentially degenerate radial jet
    exactly, not by an ellipticity assumption. -/
theorem low_target_radial_cancellation (n b : ι → ℝ) (g : ℝ) (L : ι → ι → ℝ)
    (i j k : ι) :
    (g*n i)*(n j*b k+g*L j k) - (g*n j)*(n i*b k+g*L i k) =
      g^2*(n i*L j k-n j*L i k) := by ring

end Brezis.Algebra
