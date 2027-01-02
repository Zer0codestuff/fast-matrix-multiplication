import KellerOssermanRecordTail

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

theorem finite_telescoping_width (z : ℕ→ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N,(z (j+1)-z j))=z N-z 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ,ih]; ring

/-- A monotone continuous primitive on a finite height interval has a
    subinterval carrying at least 1/N of the full height width but at most
    1/N of its primitive increase. Its endpoints are chosen by the IVT,
    valid even if the primitive has plateaus. -/
theorem wide_small_variation_interval (F : ℝ→ℝ) (a b : ℝ) (hab : a<b)
    (hF : Continuous F) (hmono : MonotoneOn F (Icc a b))
    (hinc : F a<F b) (N : ℕ) (hN : 0<N) :
    ∃ l r : ℝ,a≤l ∧ l<r ∧ r≤b ∧ (b-a)/(N:ℝ)≤r-l ∧
      F r-F l=(F b-F a)/(N:ℝ) := by
  classical
  let v := fun j : ℕ=>F a+(j:ℝ)*(F b-F a)/(N:ℝ)
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have h0 : v 0=F a := by simp [v]
  have hNt : v N=F b := by dsimp [v]; field_simp [hn.ne']; ring
  have hV : ∀ j≤N,v j∈Icc (F a) (F b) := by
    intro j hj
    have hj' : (j:ℝ)≤(N:ℝ) := by exact_mod_cast hj
    constructor
    · dsimp [v]
      linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hinc.le)) hn.le]
    · dsimp [v]
      have h : (j:ℝ)*(F b-F a)/(N:ℝ)≤F b-F a := (div_le_iff₀ hn).mpr
        (by simpa only [mul_comm (F b-F a) (N:ℝ)] using mul_le_mul_of_nonneg_right hj' (sub_nonneg.mpr hinc.le))
      linarith
  have hex : ∀ j≤N,∃ x∈Icc a b,F x=v j := fun j hj=>
    intermediate_value_Icc hab.le hF.continuousOn (hV j hj)
  let z : ℕ→ℝ := fun j=>if j=0 then a else if j=N then b else
    if hj : j≤N then Classical.choose (hex j hj) else b
  have hz0 : z 0=a := by simp [z]
  have hzN : z N=b := by simp [z,ne_of_gt hN]
  have hz : ∀ j≤N,z j∈Icc a b ∧ F (z j)=v j := by
    intro j hj
    by_cases h0' : j=0
    · subst j
      rw [hz0,h0]
      exact ⟨⟨le_rfl,hab.le⟩,rfl⟩
    · by_cases hN' : j=N
      · subst j
        rw [hzN,hNt]
        exact ⟨⟨hab.le,le_rfl⟩,rfl⟩
      · simp only [z,h0',hN',hj,dite_true,if_false]
        exact Classical.choose_spec (hex j hj)
  have hwide : ∃ j∈Finset.range N,(b-a)/(N:ℝ)≤z (j+1)-z j := by
    by_contra! h
    have hsum : (∑ j ∈ Finset.range N,(z (j+1)-z j))<∑ _ ∈ Finset.range N,(b-a)/(N:ℝ) :=
      Finset.sum_lt_sum_of_nonempty (show (Finset.range N).Nonempty from ⟨0,Finset.mem_range.mpr hN⟩) h
    rw [finite_telescoping_width z N,hzN,hz0] at hsum
    simp only [sum_const,card_range,nsmul_eq_mul] at hsum
    have hh : (N:ℝ)*((b-a)/(N:ℝ))=b-a := by field_simp [hn.ne']
    linarith
  obtain ⟨j,hj,hwidth⟩ := hwide
  have hjlt := Finset.mem_range.mp hj
  have hzj := hz j hjlt.le
  have hzj' := hz (j+1) hjlt
  have hlt : z j<z (j+1) := by
    have hh : 0<(b-a)/(N:ℝ) := div_pos (sub_pos.mpr hab) hn
    linarith
  refine ⟨z j,z (j+1),hzj.1.1,hlt,hzj'.1.2,hwidth,?_⟩
  rw [hzj.2,hzj'.2]
  simp only [v,Nat.cast_succ]
  ring

/-- The selected height window at a late record has relative primitive
    variation at most 3/N and cubic tail / spatial-width ratio at most
    4 N / (3 v^2), both tending to zero with the intended choice N=m+1. -/
theorem dyadic_record_window (F : ℝ→ℝ) (T a : ℝ) (ha : 0<a)
    (hF : Continuous F) (hmono : MonotoneOn F (Ici T)) (hpos : ∀ t≥T,0<F t)
    (hI : IntegrableOn (fun t=>(koDensity F t)^3) (Ici T) volume)
    (y : ℕ→ℝ) (hy : ∀ m,T≤y m) (hFy : ∀ m,F (y m)=(a*(2:ℝ)^m)^2)
    (hinc : StrictMono y) (hlim : Tendsto y atTop atTop)
    (m N : ℕ) (hN : 0<N)
    (hrec : ∀ l≥m,(y (l+1)-y l)/(a*(2:ℝ)^l)≤(y (m+1)-y m)/(a*(2:ℝ)^m)) :
    ∃ l r : ℝ,y m≤l ∧ l<r ∧ r≤y (m+1) ∧
      (y (m+1)-y m)/(N:ℝ)≤r-l ∧
      (a*(2:ℝ)^m)^2≤F l ∧ F r≤4*(a*(2:ℝ)^m)^2 ∧
      F r-F l=3*(a*(2:ℝ)^m)^2/(N:ℝ) ∧
      koCubicTail F (y m)≤(4/3:ℝ)*(N:ℝ)*(r-l)/(a*(2:ℝ)^m)^3 := by
  have hAB : y m<y (m+1) := hinc (Nat.lt_succ_self m)
  have hM : MonotoneOn F (Icc (y m) (y (m+1))) :=
    hmono.mono (fun x hx=>(hy m).trans hx.1)
  have hFy' : F (y (m+1))=4*(a*(2:ℝ)^m)^2 := by rw [hFy,pow_succ (2:ℝ) m]; ring
  have hInc : F (y m)<F (y (m+1)) := by
    rw [hFy m,hFy']
    nlinarith [sq_pos_of_pos (show 0<a*(2:ℝ)^m by positivity)]
  obtain ⟨l,r,hl,hlr,hr,hW,hΔ⟩ := wide_small_variation_interval F (y m) (y (m+1)) hAB hF hM hInc N hN
  have hlF := hmono (hy m) ((hy m).trans hl) hl
  have hrF := hmono ((hy m).trans (hl.trans hlr.le)) (hy (m+1)) hr
  rw [hFy m] at hlF
  rw [hFy'] at hrF
  rw [hFy',hFy m] at hΔ
  refine ⟨l,r,hl,hlr,hr,hW,hlF,hrF,by rw [hΔ]; ring,?_⟩
  have htail := ko_dyadic_record_cubic_bound F T a ha hmono hpos hI y hy hFy hinc hlim m hrec
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hwidth := (div_le_iff₀ hn).mp hW
  apply htail.trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hwidth (pow_nonneg (by positivity : 0≤a*(2:ℝ)^m) 3)]

end Brezis.RadialEnergy

