import HinvWeightedHomogeneity
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Ordinary homogeneous factors are the all-one specialization of the
weighted extremal-component argument. The same proof now also serves
the bidegree and cone-weight Hinv branches. -/
namespace M3Atoms
open MvPolynomial
variable {K X : Type*} [Field K]

theorem homogeneous_factors
    {f g : MvPolynomial X K} {h : ℕ} (hf : f≠0) (hg : g≠0)
    (hh : (f*g).IsHomogeneous h) :
    f.IsHomogeneous f.totalDegree ∧ g.IsHomogeneous g.totalDegree := by
  obtain ⟨n,m,_,hn,hm⟩:=M3Integration.weighted_homogeneous_factors (1:X→Nat) hf hg hh
  have hn':f.IsHomogeneous n:=hn
  have hm':g.IsHomogeneous m:=hm
  rw [hn'.totalDegree hf,hm'.totalDegree hg]
  exact ⟨hn',hm'⟩

set_option pp.fullNames true
#print axioms homogeneous_factors
end M3Atoms
