import PressureDecomposition

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

/-- Dimension-independent normalized scalar Bernstein inequality.
    X=qη/v, Y=|∇η|, Z=η Δη, A=η²|∇log P|²,
    T=fη/q, d=⟨n,∇η⟩, p=P/(2q²). -/
theorem bernstein_normalized_scalar (X Y Z A T d p : ℝ)
    (hX : 0≤X) (hY : 0≤Y) (hA : 0≤A) (hT : 0≤T) (hp : 0≤p)
    (hd : d≤Y) (hAs : A≤X^2/8+8*Y^2)
    (hmax : (p-1)*A+T*(X/4-4*d)+X^2/4+2*Z-2*Y^2≤0) :
    X^2≤256*Y^2+16*|Z| := by
  by_cases h : X≤16*Y
  · have hs : X^2≤(16*Y)^2 := (sq_le_sq₀ hX (by positivity)).mpr h
    nlinarith [abs_nonneg Z]
  · have hTn : 0≤T*(X/4-4*d) := mul_nonneg hT (by linarith)
    have hpa : 0≤p*A := mul_nonneg hp hA
    have hh : X^2≤80*Y^2-16*Z := by linarith
    have hz : -Z≤|Z| := neg_le_abs _
    nlinarith [sq_nonneg Y]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bernstein_scaled_log_square (n g : ι→ℝ) (X Y : ℝ)
    (hn : Algebra.sq n=1) (hg : Algebra.sq g=Y^2) :
    Algebra.sq (fun i=>X/4*n i-2*g i)≤X^2/8+8*Y^2 := by
  have hp : ∀ i,(X/4*n i-2*g i)*(X/4*n i-2*g i)≤
      2*((X/4)^2*(n i*n i))+8*(g i*g i) := by
    intro i
    nlinarith [sq_nonneg (X/4*n i+2*g i)]
  unfold Algebra.sq Algebra.dot at hn hg ⊢
  calc
    _ ≤ ∑ i,(2*((X/4)^2*(n i*n i))+8*(g i*g i)) := Finset.sum_le_sum (fun i _=>hp i)
    _ = _ := by
      simp only [Finset.sum_add_distrib,←mul_assoc,←Finset.mul_sum]
      rw [show (∑ i,2*(X/4)^2*n i*n i)=(2*(X/4)^2)*(∑ i,n i*n i) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring]
      rw [show (∑ i,8*g i*g i)=(8:ℝ)*(∑ i,g i*g i) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring]
      rw [hn,hg]
      ring

theorem bernstein_scaled_log_dot (n g : ι→ℝ) (X : ℝ)
    (hn : Algebra.sq n=1) :
    Algebra.dot n (fun i=>X/4*n i-2*g i)=X/4-2*Algebra.dot n g := by
  unfold Algebra.sq Algebra.dot at hn
  unfold Algebra.dot
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ i,n i*(X/4*n i))=(X/4)*(∑ i,n i*n i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
  have h2 : (∑ i,n i*(2*g i))=2*(∑ i,n i*g i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
  rw [h1,h2,hn,mul_one]

theorem unit_dot_le_sqrt (n g : ι→ℝ) (Y : ℝ)
    (hn : Algebra.sq n=1) (hY : 0≤Y) (hg : Algebra.sq g=Y^2) :
    Algebra.dot n g≤Y := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) n g
  have hn' : (∑ i,n i^2)=1 := by simpa [Algebra.sq,Algebra.dot,pow_two] using hn
  have hg' : (∑ i,g i^2)=Y^2 := by simpa [Algebra.sq,Algebra.dot,pow_two] using hg
  rw [hn',hg',one_mul] at hh
  change (Algebra.dot n g)^2≤Y^2 at hh
  by_contra ht
  have hp : Y<Algebra.dot n g := lt_of_not_ge ht
  nlinarith [sq_nonneg (Algebra.dot n g-Y)]

end Brezis
