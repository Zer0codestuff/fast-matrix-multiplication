import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Nonzero factors of a weighted homogeneous polynomial are weighted
homogeneous, including partial weights zero, by comparing lowest and
highest nonzero components. This handles both Segre bidegrees and
the even cone weight without separability. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial Finsupp
variable {K X : Type*} [Field K]

theorem weightedComponent_monomial (w:X→Nat) (n:Nat) (d:X→₀ Nat) (c:K) :
    weightedHomogeneousComponent w n (monomial d c)=
      if weight w d=n then monomial d c else 0 := by
  ext e
  rw [coeff_weightedHomogeneousComponent]
  by_cases he:e=d
  · subst e
    by_cases hw:weight w d=n <;> simp [hw]
  · have he':d≠e:=Ne.symm he
    by_cases hw:weight w d=n <;> simp [hw,coeff_monomial,he,he']

theorem weightedComponent_extremal_mul
    (w:X→Nat) (f g:MvPolynomial X K) (n m:Nat)
    (hcase: (∀ i ∈ f.support, n ≤ weight w i)∧(∀ j ∈ g.support, m ≤ weight w j) ∨
       (∀ i ∈ f.support, weight w i ≤ n)∧(∀ j ∈ g.support, weight w j ≤ m)) :
    weightedHomogeneousComponent w (n+m) (f*g)=
      weightedHomogeneousComponent w n f*weightedHomogeneousComponent w m g := by
  rw [f.as_sum,g.as_sum]
  simp only [map_sum,Finset.sum_mul_sum,weightedComponent_monomial,monomial_mul_monomial]
  refine Finset.sum_congr rfl fun i hi=>?_
  refine Finset.sum_congr rfl fun j hj=>?_
  rw [map_add]
  have hiff:weight w i+weight w j=n+m ↔ weight w i=n∧weight w j=m:=by
    rcases hcase with ⟨hl,hr⟩|⟨hl,hr⟩
    · have h1:=hl i hi
      have h2:=hr j hj
      omega
    · have h1:=hl i hi
      have h2:=hr j hj
      omega
  by_cases h1:weight w i=n <;> by_cases h2:weight w j=m <;>
    simp [hiff,h1,h2,monomial_mul_monomial]

theorem weightedExtremal_components (w:X→Nat) (f:MvPolynomial X K) (hf:f≠0) :
    ∃ n m:Nat,n≤m∧
      (∀ i ∈ f.support, n ≤ weight w i∧weight w i≤m)∧
      weightedHomogeneousComponent w n f≠0∧weightedHomogeneousComponent w m f≠0 := by
  let S:=f.support.image (weight w)
  have hS:S.Nonempty:=(support_nonempty.mpr hf).image _
  let n:=S.min' hS
  let m:=S.max' hS
  have hn:n∈S:=Finset.min'_mem _ _
  have hm:m∈S:=Finset.max'_mem _ _
  have hnm:n≤m:=Finset.le_max' _ _ hn
  have hbounds:∀ i ∈ f.support, n ≤ weight w i∧weight w i≤m:=fun i hi=>
    ⟨Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩),
     Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩
  have hnon:∀a∈S,weightedHomogeneousComponent w a f≠0:=by
    intro a ha hz
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp ha
    have hh:=congrArg (fun (p:MvPolynomial X K)=>p.coeff i) hz
    rw [coeff_weightedHomogeneousComponent,if_pos he] at hh
    change f.coeff i=0 at hh
    exact (MvPolynomial.mem_support_iff.mp hi) hh
  exact ⟨n,m,hnm,hbounds,hnon n hn,hnon m hm⟩

theorem weighted_homogeneous_factors
    (w:X→Nat) {f g:MvPolynomial X K} {h:Nat}
    (hf:f≠0) (hg:g≠0) (hh:(f*g).IsWeightedHomogeneous w h) :
    ∃ n m:Nat,n+m=h∧f.IsWeightedHomogeneous w n∧g.IsWeightedHomogeneous w m := by
  obtain ⟨a,b,hab,hfbd,hfa,hfb⟩:=weightedExtremal_components w f hf
  obtain ⟨c,d,hcd,hgbd,hgc,hgd⟩:=weightedExtremal_components w g hg
  have hmin:weightedHomogeneousComponent w (a+c) (f*g)≠0:=by
    rw [weightedComponent_extremal_mul w f g a c
      (Or.inl ⟨fun i hi=>(hfbd i hi).1,fun j hj=>(hgbd j hj).1⟩)]
    exact mul_ne_zero hfa hgc
  have hmax:weightedHomogeneousComponent w (b+d) (f*g)≠0:=by
    rw [weightedComponent_extremal_mul w f g b d
      (Or.inr ⟨fun i hi=>(hfbd i hi).2,fun j hj=>(hgbd j hj).2⟩)]
    exact mul_ne_zero hfb hgd
  have h1:a+c=h:=by by_contra hn;exact hmin (hh.weightedHomogeneousComponent_ne _ hn)
  have h2:b+d=h:=by by_contra hn;exact hmax (hh.weightedHomogeneousComponent_ne _ hn)
  have hab':a=b:=by omega
  have hcd':c=d:=by omega
  refine ⟨a,c,h1,?_,?_⟩
  · intro i hi
    have hbnd:=hfbd i (MvPolynomial.mem_support_iff.mpr hi)
    omega
  · intro j hj
    have hbnd:=hgbd j (MvPolynomial.mem_support_iff.mpr hj)
    omega

theorem weighted_homogeneous_degree_unique (w:X→Nat) {p:MvPolynomial X K} {a b:Nat}
    (hp:p≠0) (ha:p.IsWeightedHomogeneous w a) (hb:p.IsWeightedHomogeneous w b) :
    a=b := by
  obtain ⟨i,hi⟩:=support_nonempty.mpr hp
  exact (ha (MvPolynomial.mem_support_iff.mp hi)).symm.trans (hb (MvPolynomial.mem_support_iff.mp hi))

set_option pp.fullNames true
#print axioms weightedComponent_monomial
#print axioms weightedComponent_extremal_mul
#print axioms weightedExtremal_components
#print axioms weighted_homogeneous_factors
#print axioms weighted_homogeneous_degree_unique
end M3Integration
