import MixedForm

open Finset BigOperators
namespace Brezis.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem component_abs_le_sqrt_sq (z : ι → ℝ) (i : ι) :
    |z i|≤Real.sqrt (sq z) := by
  have hh : (z i)^2≤sq z := by
    unfold sq dot
    exact single_le_sum (f:=fun i => z i*z i) (fun j _ => mul_self_nonneg (z j)) (mem_univ i) |> fun h => by simpa [pow_two] using h
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (sq_nonneg z)]
  exact hh

theorem entry_abs_le_sqrt_frob (A : ι → ι → ℝ) (i j : ι) :
    |A i j|≤Real.sqrt (frob A) := by
  have hh : (A i j)^2≤frob A := by
    unfold frob
    apply le_trans (single_le_sum (f:=fun j => (A i j)^2) (fun a _ => _root_.sq_nonneg _) (mem_univ j))
      (single_le_sum (f:=fun i => ∑ j,(A i j)^2) (fun a _ => sum_nonneg (fun b _ => _root_.sq_nonneg _)) (mem_univ i))
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (frob_nonneg A)]
  exact hh

theorem dot_abs_bound_of_entries (a b : ι → ℝ) (s t : ℝ)
    (hs : 0≤s) (ht : 0≤t) (ha : ∀ i, |a i|≤s) (hb : ∀ i, |b i|≤t) :
    |dot a b|≤(Fintype.card ι : ℝ)*s*t := by
  unfold dot
  calc
    _ ≤ ∑ i, |a i*b i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, s*t := sum_le_sum (fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (ha i) (hb i) (abs_nonneg _) hs)
    _ = _ := by simp; ring

/-- The nondegenerate div/curl coefficient controls the deviation of the
    null flux from the genuine Jacobian. Explicit fixed-dimension bound. -/
theorem nullFlux_entry_defect (A : ι → ι → ℝ) (n b : ι → ℝ) (k : ℝ)
    (hn : sq n=1) (hb : sq b≤frob A)
    (htr : tr A=k*dot n b)
    (hc : ∀ i j, A j i-A i j=k*(b i*n j-b j*n i)) (i j : ι) :
    |nullFlux A i j-A i j|≤((Fintype.card ι : ℝ)+2)*|k| *Real.sqrt (frob A) := by
  let s := Real.sqrt (frob A)
  have hs : 0≤s := Real.sqrt_nonneg _
  have hn' : ∀ i, |n i|≤1 := by
    intro i
    have hh := component_abs_le_sqrt_sq n i
    simpa [hn] using hh
  have hb' : ∀ i, |b i|≤s := fun i =>
    (component_abs_le_sqrt_sq b i).trans (Real.sqrt_le_sqrt hb)
  have hdot : |dot n b|≤(Fintype.card ι : ℝ)*s := by
    simpa using dot_abs_bound_of_entries n b 1 s zero_le_one hs hn' hb'
  have hdet : |b i*n j-b j*n i|≤2*s := by
    have h1 := mul_le_mul (hb' i) (hn' j) (abs_nonneg _) hs
    have h2 := mul_le_mul (hb' j) (hn' i) (abs_nonneg _) hs
    rw [←abs_mul] at h1 h2
    exact (abs_sub _ _).trans (by linarith)
  have hcurl : |A j i-A i j|≤|k| *(2*s) := by
    rw [hc,abs_mul]
    exact mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
  have htrace : |tr A|≤|k| *((Fintype.card ι : ℝ)*s) := by
    rw [htr,abs_mul]
    exact mul_le_mul_of_nonneg_left hdot (abs_nonneg _)
  unfold nullFlux
  have hdiag : |(if i=j then tr A else 0)|≤|k| *((Fintype.card ι : ℝ)*s) := by
    split_ifs
    · exact htrace
    · rw [abs_zero]
      positivity
  have heq : A j i-(if i=j then tr A else 0)-A i j =
      (A j i-A i j)-(if i=j then tr A else 0) := by ring
  rw [heq]
  calc
    _ ≤ |A j i-A i j|+|(if i=j then tr A else 0)| := abs_sub _ _
    _ ≤ |k| *(2*s)+|k| *((Fintype.card ι : ℝ)*s) := add_le_add hcurl hdiag
    _ = _ := by dsimp [s]; ring

/-- Entrywise bound of the radial derivative action, without any spectral
    argument. The dimension constant is harmless in the vanishing primitive
    compactness regime. -/
theorem radialAction_entry_bound (ψ β : ℝ) (z : ι → ℝ) (A : ι → ι → ℝ)
    (hψ : 0≤ψ) (hβ : 0≤β) (i j : ι) :
    |radialAction ψ β z A i j|≤
      (ψ+β*(Fintype.card ι : ℝ)*sq z)*Real.sqrt (frob A) := by
  let S := Real.sqrt (sq z)
  let T := Real.sqrt (frob A)
  have hS : 0≤S := Real.sqrt_nonneg _
  have hT : 0≤T := Real.sqrt_nonneg _
  have hi := component_abs_le_sqrt_sq z i
  have hdot : |∑ k,z k*A k j|≤(Fintype.card ι : ℝ)*S*T :=
    dot_abs_bound_of_entries z (fun k => A k j) S T hS hT
      (component_abs_le_sqrt_sq z) (fun i => entry_abs_le_sqrt_frob A i j)
  have h1 := mul_le_mul_of_nonneg_left (entry_abs_le_sqrt_frob A i j) hψ
  have h2 := mul_le_mul_of_nonneg_left hi hβ
  have h3 := mul_le_mul h2 hdot (abs_nonneg _) (mul_nonneg hβ hS)
  unfold radialAction
  have hh := abs_add_le (ψ*A i j) (β*z i*(∑ k,z k*A k j))
  rw [abs_mul,abs_of_nonneg hψ,abs_mul,abs_mul,abs_of_nonneg hβ] at hh
  have he : (β*S)*((Fintype.card ι : ℝ)*S*T)=β*(Fintype.card ι : ℝ)*sq z*T := by
    have hh : S^2=sq z := Real.sq_sqrt (sq_nonneg _)
    calc
      _ = β*(Fintype.card ι : ℝ)*S^2*T := by ring
      _ = _ := by rw [hh]
  change β*|z i| *|∑ k,z k*A k j| ≤ (β*S)*((Fintype.card ι : ℝ)*S*T) at h3
  rw [he] at h3
  change _ ≤ (ψ+β*(Fintype.card ι : ℝ)*sq z)*T
  linarith

/-- Exact near-mean coercivity of the mixed target energy.  The scalar
    smallness condition follows from k→0 and β|z|²/ψ=O(log(1/η))
    in the actual weight construction. -/
theorem near_mean_mixed_lower (A : ι → ι → ℝ) (n b z : ι → ℝ) (k ψ β : ℝ)
    (hn : sq n=1) (hb : sq b≤frob A)
    (htr : tr A=k*dot n b)
    (hc : ∀ i j, A j i-A i j=k*(b i*n j-b j*n i))
    (hψ : 0≤ψ) (hβ : 0≤β)
    (hsmall : (Fintype.card ι : ℝ)^2*((Fintype.card ι : ℝ)+2)*|k| *
      (ψ+β*(Fintype.card ι : ℝ)*sq z)≤ψ/2) :
    ψ*compensatedEnergy A/2≤pairFrob (radialAction ψ β z A) (nullFlux A) := by
  let N := (Fintype.card ι : ℝ)
  let T := Real.sqrt (frob A)
  let U := ψ+β*N*sq z
  let C := (N+2)*|k| *U
  have hT : 0≤T := Real.sqrt_nonneg _
  have hN : 0≤N := by dsimp [N]; positivity
  have hU : 0≤U := add_nonneg hψ (mul_nonneg (mul_nonneg hβ hN) (sq_nonneg _))
  have hC : 0≤C := by dsimp [C]; positivity
  let B := radialAction ψ β z A
  have hentry : ∀ i j, -(C*frob A)≤B i j*(nullFlux A i j-A i j) := by
    intro i j
    have hh1 : |B i j|≤U*T := radialAction_entry_bound ψ β z A hψ hβ i j
    have hh2 : |nullFlux A i j-A i j|≤(N+2)*|k| *T :=
      nullFlux_entry_defect A n b k hn hb htr hc i j
    have hh := mul_le_mul hh1 hh2 (abs_nonneg _) (mul_nonneg hU hT)
    rw [←abs_mul] at hh
    have he : (U*T)*((N+2)*|k| *T)=C*frob A := by
      have hTT : T^2=frob A := Real.sq_sqrt (frob_nonneg _)
      calc
        _ = C*T^2 := by dsimp [C]; ring
        _ = _ := by rw [hTT]
    rw [he] at hh
    exact (abs_le.mp hh).1
  have hsum : -(N^2*C*frob A)≤∑ i,∑ j,B i j*(nullFlux A i j-A i j) := by
    have hh : (∑ i : ι,∑ j : ι,-(C*frob A))≤∑ i,∑ j,B i j*(nullFlux A i j-A i j) :=
      sum_le_sum fun i _=>sum_le_sum fun j _=>hentry i j
    have he : (∑ i : ι,∑ j : ι,-(C*frob A))=-(N^2*C*frob A) := by
      simp [N]; ring
    rwa [he] at hh
  have hr : pairFrob B (nullFlux A) =
      pairFrob B A+∑ i,∑ j,B i j*(nullFlux A i j-A i j) := by
    unfold pairFrob
    simp only [←sum_add_distrib,←mul_add]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  have hl := radial_action_lower ψ β z A hβ
  change ψ*frob A≤pairFrob B A at hl
  have hsm : N^2*C≤ψ/2 := by dsimp [N,C,U]; linarith
  have hsm' := mul_le_mul_of_nonneg_right hsm (frob_nonneg A)
  have hE : compensatedEnergy A≤frob A := by
    unfold compensatedEnergy
    have hc' : 0≤curlEnergy A := by
      unfold curlEnergy
      exact div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>_root_.sq_nonneg _) (by norm_num)
    nlinarith
  have hE' := mul_le_mul_of_nonneg_left hE hψ
  rw [hr]
  linarith

/-- Low-target correction bound, quantitatively independent of the radial
    derivative, which is exactly cancelled by the primitive correction. -/
theorem low_target_corrected_bound (n b : ι → ℝ) (g d E C : ℝ) (L : ι → ι → ℝ)
    (hn : sq n=1) (hg : 0≤g) (hd : 0≤d) (hE : 0≤E) (hC : 0≤C)
    (hgd : g≤C*d) (hcontrol : g^2*frob L≤E) (i j k : ι) :
    |(g*n i)*(n j*b k+g*L j k)-(g*n j)*(n i*b k+g*L i k)|≤
      2*C*d*Real.sqrt E := by
  rw [low_target_radial_cancellation]
  have hn' : ∀ i, |n i|≤1 := by intro i; simpa [hn] using component_abs_le_sqrt_sq n i
  have h1 := mul_le_mul (hn' i) (entry_abs_le_sqrt_frob L j k) (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul (hn' j) (entry_abs_le_sqrt_frob L i k) (abs_nonneg _) zero_le_one
  rw [←abs_mul,one_mul] at h1 h2
  have hb : |n i*L j k-n j*L i k|≤2*Real.sqrt (frob L) := (abs_sub _ _).trans (by linarith)
  have hh := mul_le_mul_of_nonneg_left hb (_root_.sq_nonneg g)
  rw [abs_mul,abs_of_nonneg (_root_.sq_nonneg g)]
  have hs : g*Real.sqrt (frob L)≤Real.sqrt E := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (frob_nonneg _),Real.sq_sqrt hE]
    exact hcontrol
  have hh1 := mul_le_mul_of_nonneg_left hs hg
  have hh2 := mul_le_mul_of_nonneg_right hgd (Real.sqrt_nonneg E)
  nlinarith

end Brezis.Algebra
