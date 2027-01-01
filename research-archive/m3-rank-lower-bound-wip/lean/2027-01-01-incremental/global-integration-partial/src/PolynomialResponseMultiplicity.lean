import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Defs

/-! Exact root multiplicities for the degree-six kernel curve.
A single response relation gives a simple determinant root; two
independent relations give a zero matrix and hence a double root.
Thirteen weighted nodes force the degree-twelve determinant
polynomial to vanish, including in positive characteristic. -/
noncomputable section
open Classical
open scoped BigOperators
namespace M3Integration
open Polynomial
variable {F J:Type*} [Field F] [Fintype J] [DecidableEq J]

theorem determinant_double_root (a b c d:F[X]) (t:F)
    (ha:a.eval t=0) (hb:b.eval t=0) (hc:c.eval t=0) (hd:d.eval t=0):
    (X-C t)^2∣a*d-b*c := by
  obtain ⟨a',ha'⟩:=dvd_iff_isRoot.mpr ha
  obtain ⟨b',hb'⟩:=dvd_iff_isRoot.mpr hb
  obtain ⟨c',hc'⟩:=dvd_iff_isRoot.mpr hc
  obtain ⟨d',hd'⟩:=dvd_iff_isRoot.mpr hd
  refine ⟨a'*d'-b'*c',?_⟩
  rw [ha',hb',hc',hd']
  ring

theorem weighted_root_count (p:F[X]) (hp:p≠0) (t:J→F) (ht:Function.Injective t)
    (m:J→Nat) (hm:∀ j,0<m j) (hdiv:∀ j,(X-C (t j))^(m j)∣p):
    (∑ j,m j)≤p.natDegree := by
  classical
  have hc(j:J):m j≤p.roots.count (t j):=by
    rw [count_roots]
    exact (le_rootMultiplicity_iff hp).mpr (hdiv j)
  let S:=Finset.univ.image t
  have hS:S⊆p.roots.toFinset:=by
    intro x hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (lt_of_lt_of_le (hm j) (hc j)))
  calc
    (∑ j,m j)≤∑ j,p.roots.count (t j):=Finset.sum_le_sum (fun j _=>hc j)
    _=∑ x∈S,p.roots.count x:=by rw [show S=Finset.univ.image t from rfl,Finset.sum_image (fun _ _ _ _ h=>ht h)]
    _≤∑ x∈p.roots.toFinset,p.roots.count x:=Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>Nat.zero_le _)
    _=p.roots.card:=Multiset.toFinset_sum_count_eq _
    _≤p.natDegree:=Polynomial.card_roots' p

theorem sextic_response_det_zero
    (a b c d:F[X]) (ha:a.natDegree≤6) (hb:b.natDegree≤6)
    (hc:c.natDegree≤6) (hd:d.natDegree≤6)
    (t:J→F) (ht:Function.Injective t) (m:J→Nat)
    (hm:∀ j,m j=1∨m j=2) (hcount:13≤∑ j,m j)
    (hroot:∀ j,(a*d-b*c).eval (t j)=0)
    (hdouble:∀ j,m j=2→a.eval (t j)=0∧b.eval (t j)=0∧c.eval (t j)=0∧d.eval (t j)=0):
    a*d-b*c=0 := by
  by_contra hp
  have hdeg:(a*d-b*c).natDegree≤12:=
    natDegree_sub_le_of_le (natDegree_mul_le_of_le ha hd) (natDegree_mul_le_of_le hb hc)
  have hmpos(j:J):0<m j:=by rcases hm j with h|h <;> omega
  have hdiv(j:J):(X-C (t j))^(m j)∣a*d-b*c:=by
    rcases hm j with h|h
    · rw [h,pow_one]
      exact dvd_iff_isRoot.mpr (hroot j)
    · rw [h]
      obtain ⟨ha',hb',hc',hd'⟩:=hdouble j h
      exact determinant_double_root a b c d (t j) ha' hb' hc' hd'
  have hh:=weighted_root_count (a*d-b*c) hp t ht m hmpos hdiv
  omega

set_option pp.fullNames true
#print axioms determinant_double_root
#print axioms weighted_root_count
#print axioms sextic_response_det_zero
end M3Integration
