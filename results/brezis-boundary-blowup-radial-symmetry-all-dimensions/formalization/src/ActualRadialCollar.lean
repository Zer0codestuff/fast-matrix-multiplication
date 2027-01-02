import Statement
import RadialCollarSqueeze
import SphericalExtremaViscosity

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

attribute [local irreducible] Module.finrank Laplacian.laplacian stdOrthonormalBasis

/-- Faithful radial collar for the actual original large solution.
    Both comparison profiles solve the ORIGINAL reaction and blow up
    at radius one. No additional monotonicity of f is assumed. -/
theorem actual_radial_collar (n : ℕ) (hn : 2≤n) (F f : ℝ→ℝ) (u : E n→ℝ)
    (hf : ContDiff ℝ 1 f) (hKO : KellerOsserman f F) (hu : LargeSolution f u) :
    ∃ a : ℝ,0<a ∧ a<1 ∧ ∃ Y V Z W : ℝ→ℝ,
      (∀ r∈Ioo a 1,HasDerivAt Y (V r) r ∧
        HasDerivAt V (f (Y r)-(n-1:ℕ)/ (r:ℝ)*V r) r ∧
        HasDerivAt Z (W r) r ∧
        HasDerivAt W (f (Z r)-(n-1:ℕ)/ (r:ℝ)*W r) r) ∧
      (∀ x : E n,‖x‖∈Ioo a 1→Y ‖x‖≤u x ∧ u x≤Z ‖x‖) ∧
      Tendsto Y (𝓝[<] (1:ℝ)) atTop ∧ Tendsto Z (𝓝[<] (1:ℝ)) atTop := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let m := n-1
  have hm : Module.finrank ℝ (E n)=m+1 := by
    have hh : Module.finrank ℝ (E n)=n := by simpa [E]
    rw [hh]; dsimp [m]; omega
  have hopen : IsOpen (unitBall n) := isOpen_ball
  have hU : ∀ x : E n,‖x‖<1→ContDiffAt ℝ 2 u x := by
    intro x hx
    apply hu.1.contDiffAt
    apply hopen.mem_nhds
    simpa [unitBall,mem_ball,dist_zero_right] using hx
  have hP : ∀ x : E n, ‖x‖<1→(Δ u) x=f (u x) := by
    intro x hx
    have hmem : x∈unitBall n := by simpa [unitBall,mem_ball,dist_zero_right] using hx
    have hs : UniqueDiffOn ℝ (unitBall n) := hopen.uniqueDiffOn
    have hh := hu.2.1 x hmem
    rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ hs hmem,
      iteratedFDerivWithin_eq_iteratedFDeriv hs (hU x hx) hmem] at hh
    rwa [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have huc : ∀ b<1,ContinuousOn u (closedBall (0:E n) b) := by
    intro b hb
    exact hu.1.continuousOn.mono (fun x hx=>by
      simp only [mem_closedBall,dist_zero_right] at hx
      simpa [unitBall,mem_ball,dist_zero_right] using hx.trans_lt hb)
  obtain ⟨hF,T,hpos,hI⟩ := hKO
  obtain ⟨G,g,hg,hG,hgn,hg0,hEq,hGI⟩ := RadialEnergy.radial_reaction_cutoff F f T hf hF hpos
    (RadialEnergy.koDensity_integrable_Ici F T hI)
  have hblow := boundary_uniform u hu.2.2
  obtain ⟨a₀,ha₀,hhigh⟩ := hblow (T+1)
  let a := (max a₀ 0+1)/2
  have haa₀ : a₀<a := by dsimp [a]; have h : max a₀ 0<1 := max_lt ha₀ zero_lt_one; linarith [le_max_left a₀ 0]
  have ha : 0<a := by dsimp [a]; positivity
  have ha1 : a<1 := by dsimp [a]; linarith [max_lt ha₀ zero_lt_one]
  have hLu : ∀ x : E n,a≤‖x‖→‖x‖<1→T+1<u x := fun x hx hx1=>
    hhigh x (by simpa [unitBall,mem_ball,dist_zero_right] using hx1) (haa₀.trans_le hx)
  let L := shellMin u
  let U := shellMax u
  have hLU : ∀ t∈Ico a 1,T≤L t ∧ L t≤U t := by
    intro t ht
    let b := (t+1)/2
    have htb : t≤b := by dsimp [b]; linarith [ht.2]
    have hb : b<1 := by dsimp [b]; linarith [ht.2]
    obtain ⟨e,he,hE,hM⟩ := shellMin_attains u t b (ha.le.trans ht.1) htb (huc b hb)
    obtain ⟨e',he',hE',hM'⟩ := shellMax_attains u t b (ha.le.trans ht.1) htb (huc b hb)
    have hen : ‖e‖=1 := by simpa [mem_sphere,dist_zero_right] using he
    have hnorm : ‖t • e‖=t := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha.le.trans ht.1),hen,mul_one]
    rw [show L t=shellMin u t from rfl,show U t=shellMax u t from rfl,hE]
    refine ⟨?_,hM' e he⟩
    have hh := hLu (t • e) (by rw [hnorm]; exact ht.1) (by rw [hnorm]; exact ht.2)
    linarith
  have hshell : ∀ b∈Ioo a 1,
      RadialEnergy.scalarSubsolution (RadialEnergy.radialCoefficient m a) g U a b ∧
      RadialEnergy.scalarSupersolution (RadialEnergy.radialCoefficient m a) g L a b := by
    intro b hb
    exact shell_viscosity u g m hm a b ha hb.1 (huc b hb.2) (fun x hx=>by
      have hh := hLu x hx.1.le (hx.2.trans hb.2)
      exact ⟨hU x (hx.2.trans hb.2), (hP x (hx.2.trans hb.2)).trans (hEq (u x) hh.le).2.symm⟩)
  have hLc : ContinuousOn L (Ico a 1) := by
    intro t ht
    let b := (t+1)/2
    have htb : t<b := by dsimp [b]; linarith [ht.2]
    have hb : b<1 := by dsimp [b]; linarith [ht.2]
    apply (shellMin_continuousOn u a b ha.le (ht.1.trans htb.le) (huc b hb) t ⟨ht.1,htb.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)] with x hx hxb
    exact ⟨hx.1,hxb.le⟩
  have hUc : ContinuousOn U (Ico a 1) := by
    intro t ht
    let b := (t+1)/2
    have htb : t<b := by dsimp [b]; linarith [ht.2]
    have hb : b<1 := by dsimp [b]; linarith [ht.2]
    apply (shellMax_continuousOn u a b ha.le (ht.1.trans htb.le) (huc b hb) t ⟨ht.1,htb.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)] with x hx hxb
    exact ⟨hx.1,hxb.le⟩
  have hLlim : Tendsto L (𝓝[<] (1:ℝ)) atTop := by
    apply Filter.tendsto_atTop.mpr
    intro B
    obtain ⟨q,hq,hqU⟩ := hblow B
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (max_lt hq zero_lt_one)),
      self_mem_nhdsWithin] with t ht ht1
    have hqT : q<t := (le_max_left _ _).trans_lt (Set.mem_Ioi.mp ht)
    have ht0 : 0<t := (le_max_right _ _).trans_lt (Set.mem_Ioi.mp ht)
    let b := (t+1)/2
    have htb : t≤b := by dsimp [b]; linarith [Set.mem_Iio.mp ht1]
    have hb : b<1 := by dsimp [b]; linarith [Set.mem_Iio.mp ht1]
    obtain ⟨e,he,hE,_⟩ := shellMin_attains u t b ht0.le htb (huc b hb)
    have hen : ‖e‖=1 := by simpa [mem_sphere,dist_zero_right] using he
    have hnorm : ‖t • e‖=t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht0,hen,mul_one]
    change B≤shellMin u t
    rw [hE]
    exact (hqU _ (by simpa [unitBall,mem_ball,dist_zero_right,hnorm] using ht1)
      (by rwa [hnorm])).le
  obtain ⟨Y,V,Z,W,hjet,hYlim,hZlim⟩ := RadialEnergy.radial_collar_squeeze G g L U m T a 1 ha ha1 hg hG hgn hg0
    (fun t ht=>by rw [(hEq t ht).1]; exact (hpos t (by linarith)).2) hGI hLU hLc hUc
    (fun b hb=>(hshell b hb).2) (fun b hb=>(hshell b hb).1) hLlim
  have hvY := eventually_nhdsWithin_iff.mp (Filter.tendsto_atTop.mp hYlim (T+1))
  have hvZ := eventually_nhdsWithin_iff.mp (Filter.tendsto_atTop.mp hZlim (T+1))
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp (hvY.and hvZ)
  let a' := max a (1-ε/2)
  have ha' : 0<a' := ha.trans_le (le_max_left _ _)
  have ha'1 : a'<1 := max_lt ha1 (by linarith)
  refine ⟨a',ha',ha'1,Y,V,Z,W,?_,?_,hYlim,hZlim⟩
  · intro r hr
    have hra : a<r := (le_max_left _ _).trans_lt hr.1
    have hnear : r∈ball (1:ℝ) ε := by
      rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hr.2)]
      have hh := (le_max_right a (1-ε/2)).trans_lt hr.1
      linarith
    obtain ⟨hy,hz⟩ := hε' hnear
    have hp := hjet r ⟨hra,hr.2⟩
    have heY := (hEq (Y r) (hy hr.2)).2
    have heZ := (hEq (Z r) (hz hr.2)).2
    exact ⟨hp.2.2.2.1,by simpa only [m,heY] using hp.2.2.2.2.1,
      hp.2.2.2.2.2.1,by simpa only [m,heZ] using hp.2.2.2.2.2.2⟩
  · intro x hx
    have hxa : a<‖x‖ := (le_max_left _ _).trans_lt hx.1
    have hxn : x≠0 := norm_ne_zero_iff.mp (ha.trans hxa).ne'
    let b := (‖x‖+1)/2
    have hxb : ‖x‖≤b := by dsimp [b]; linarith [hx.2]
    have hb : b<1 := by dsimp [b]; linarith [hx.2]
    have hh := shell_extrema_at u x b hxb hxn (huc b hb)
    have hj := hjet ‖x‖ ⟨hxa,hx.2⟩
    exact ⟨hj.2.1.trans hh.1,hh.2.trans hj.2.2.1⟩

end Brezis
