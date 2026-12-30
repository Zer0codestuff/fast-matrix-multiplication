import Chart730Projection
import Mathlib.Tactic.LinearCombination
/-! Final mixed-slot projection in chart 1 (z=0). -/
open scoped Matrix
namespace M3Low223
variable {K : Type*} [Field K]

def p19 (d : K) : M23 (K:=K) := !![1,-1,-1;1-d,-(1-d),-(1-d)]
def p110 (b : K) : M23 (K:=K) := !![0,0,0;-1,b,1]
def p1Mix (a d : K) : M23 (K:=K) := !![-a,a,1+a;-a*(1-d),a*(1-d),(1+a)*(1-d)]

theorem mixed730_one_refine (a b d delta : K) (r : Fin 3→K)
    (k9 k10 k11 kmix : K) (v : M23 (K:=K))
    (hdelta : delta≠0) (hr : r≠0) (hv : v≠0)
    (hnot : r 1=0 → r 2=0 → delta+(1+a)*r 0≠0)
    (h9 : ∀ i j,k9*p19 d i j = r 0*v i j)
    (h10 : ∀ i j,k10*p110 b i j = -r 1*v i j)
    (h11 : ∀ i j,k11*p11 i j = -r 2*v i j)
    (hmix : ∀ i j,kmix*p1Mix a d i j = -(delta+(1+a)*r 0)*v i j) :
    a=0 ∧ d=1 ∧ r 0=0 ∧ r 1=0 ∧ r 2≠0 ∧
      k9=0 ∧ k10=0 ∧ k11≠0 ∧ kmix≠0 := by
  classical
  have hkill (k : K) (h : ∀ i j,k*v i j=0) : k=0 := by
    by_contra hn
    apply hv
    ext i j
    exact (mul_eq_zero.mp (h i j)).resolve_left hn
  have hf : delta+(1+a)*r 0≠0 := by
    intro hz
    have hr0:r 0≠0 := by
      intro h
      rw [h,mul_zero,add_zero] at hz
      exact hdelta hz
    have hk:k9≠0 := by
      intro h
      apply hr0
      apply hkill
      intro i j
      simpa [h] using (h9 i j).symm
    have hv0:v 0 0≠0 := by
      intro h
      have he := h9 0 0
      apply hk
      simpa [p19,h] using he
    have he1 : 0 = -r 1*v 0 0 := by simpa [p110] using h10 0 0
    have he2 : 0 = -r 2*v 0 0 := by simpa [p11] using h11 0 0
    exact hnot (neg_eq_zero.mp ((mul_eq_zero.mp he1.symm).resolve_right hv0))
      (neg_eq_zero.mp ((mul_eq_zero.mp he2.symm).resolve_right hv0)) hz
  have hm : kmix≠0 := by
    intro hk
    have hh := hkill (-(delta+(1+a)*r 0)) (fun i j=>by simpa [hk] using (hmix i j).symm)
    exact hf (neg_eq_zero.mp hh)
  have hvsum : v 0 0+v 0 2≠0 := by
    intro hz
    have e0 : kmix*(-a)=-(delta+(1+a)*r 0)*v 0 0 := by simpa [p1Mix] using hmix 0 0
    have e2 : kmix*(1+a)=-(delta+(1+a)*r 0)*v 0 2 := by simpa [p1Mix] using hmix 0 2
    have hh : kmix=0 := by linear_combination e0+e2-(delta+(1+a)*r 0)*hz
    exact hm hh
  have hr0 : r 0=0 := by
    have e0 : k9 = r 0*v 0 0 := by simpa [p19] using h9 0 0
    have e2 : -k9 = r 0*v 0 2 := by simpa [p19] using h9 0 2
    have hh : r 0*(v 0 0+v 0 2)=0 := by linear_combination -e0-e2
    exact (mul_eq_zero.mp hh).resolve_right hvsum
  have hr1 : r 1=0 := by
    have e0 : 0 = -r 1*v 0 0 := by simpa [p110] using h10 0 0
    have e2 : 0 = -r 1*v 0 2 := by simpa [p110] using h10 0 2
    have hh : r 1*(v 0 0+v 0 2)=0 := by linear_combination e0+e2
    exact (mul_eq_zero.mp hh).resolve_right hvsum
  have hr2 : r 2≠0 := by
    intro h
    apply hr
    funext j
    fin_cases j <;> assumption
  have hv00:v 0 0=0 := by
    have e : 0 = -r 2*v 0 0 := by simpa [p11] using h11 0 0
    exact (mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr hr2)
  have ha : a=0 := by
    have e : kmix*(-a)=0 := by simpa [p1Mix,hv00] using hmix 0 0
    exact neg_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hm)
  have hv12:v 1 2=0 := by
    have e : 0 = -r 2*v 1 2 := by simpa [p11] using h11 1 2
    exact (mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr hr2)
  have hd : d=1 := by
    have e : kmix*(1-d)=0 := by simpa [p1Mix,ha,hv12] using hmix 1 2
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hm)).symm
  have hk9 : k9=0 := by simpa [p19,hr0] using h9 0 0
  have hk10 : k10=0 := by simpa [p110,hr1] using h10 1 0
  have hk11 : k11≠0 := by
    intro h
    have hh := hkill (-r 2) (fun i j=>by simpa [h] using (h11 i j).symm)
    exact hr2 (neg_eq_zero.mp hh)
  exact ⟨ha,hd,hr0,hr1,hr2,hk9,hk10,hk11,hm⟩

#print axioms mixed730_one_refine
end M3Low223
