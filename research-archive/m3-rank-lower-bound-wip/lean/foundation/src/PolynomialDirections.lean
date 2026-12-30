import WeakPlane
import MMRank.GenericMatrixDirections
/-! Finite simultaneous open evaluation constraints for coefficient banks.
Uses the publicly licensed, pinned Ivanov polynomial-open helper through
its module interface; no additional axiom. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Pointcap M3Foundation
open MvPolynomial
variable {K P Q I : Type*} [Field K] [Infinite K] [Fintype Q] [Fintype I]

noncomputable def matrixMinorPoly (A B : Matrix P Q K) (p q : P) : MvPolynomial Q K :=
  MMRank.matrixVectorPolynomial A p * MMRank.matrixVectorPolynomial B q -
    MMRank.matrixVectorPolynomial A q * MMRank.matrixVectorPolynomial B p

theorem matrixMinorPoly_eval (A B : Matrix P Q K) (p q : P) (eta : Q→K) :
    MvPolynomial.eval eta (matrixMinorPoly A B p q)=
      (A.mulVec eta) p*(B.mulVec eta) q-(A.mulVec eta) q*(B.mulVec eta) p := by
  simp [matrixMinorPoly,MMRank.matrixVectorPolynomial_eval]

/-- The same evaluation simultaneously distinguishes all pairs that are
not identically pointwise dependent, and no nonzero bank vanishes. -/
theorem matrix_direction_open (A : I→Matrix P Q K) (hnz : ∀ i,A i≠0) :
    ∃ g : MvPolynomial Q K,g≠0 ∧ ∀ eta, MvPolynomial.eval eta g≠0 →
      (∀ i,(A i).mulVec eta≠0) ∧ MMRank.MatrixDirectionGeneric A eta := by
  classical
  let Bad := {ij : I×I // ∃ eta p q,
    (A ij.1).mulVec eta p*(A ij.2).mulVec eta q ≠
      (A ij.1).mulVec eta q*(A ij.2).mulVec eta p}
  have hn (i : I) : ∃ p q,A i p q≠0 := by
    by_contra! hn
    apply hnz i
    ext p q
    exact hn p q
  choose p q hpq using hn
  have hB (ij : Bad) : ∃ eta p q,
    (A ij.val.1).mulVec eta p*(A ij.val.2).mulVec eta q ≠
      (A ij.val.1).mulVec eta q*(A ij.val.2).mulVec eta p := ij.property
  choose e a b hab using hB
  let f : Sum I Bad → MvPolynomial Q K := Sum.elim
    (fun i => MMRank.matrixVectorPolynomial (A i) (p i))
    (fun ij => matrixMinorPoly (A ij.val.1) (A ij.val.2) (a ij) (b ij))
  have hf (j : Sum I Bad) : f j≠0 := by
    cases j with
    | inl i =>
      intro he
      have hh := congrArg (MvPolynomial.eval (Pi.single (q i) (1 : K))) he
      change MvPolynomial.eval _ (MMRank.matrixVectorPolynomial (A i) (p i))=0 at hh
      rw [MMRank.matrixVectorPolynomial_eval,Matrix.mulVec_single_one] at hh
      exact hpq i hh
    | inr ij =>
      intro he
      have hh := congrArg (MvPolynomial.eval (e ij)) he
      change MvPolynomial.eval _ (matrixMinorPoly _ _ _ _)=0 at hh
      rw [matrixMinorPoly_eval] at hh
      exact hab ij (sub_eq_zero.mp hh)
  obtain ⟨g,hg,hgood⟩ := MMRank.polynomial_open_finset f hf
  refine ⟨g,hg,fun eta heta => ⟨?_,?_⟩⟩
  · intro i he
    apply hgood eta heta (Sum.inl i)
    change MvPolynomial.eval eta (MMRank.matrixVectorPolynomial (A i) (p i))=0
    rw [MMRank.matrixVectorPolynomial_eval,he]
    rfl
  · intro i j hcross x a' b'
    by_contra hne
    let ij : Bad := ⟨(i,j),x,a',b',hne⟩
    apply hgood eta heta (Sum.inr ij)
    change MvPolynomial.eval eta (matrixMinorPoly (A i) (A j) (a ij) (b ij))=0
    rw [matrixMinorPoly_eval,hcross]
    exact sub_self _

#print axioms matrixMinorPoly_eval
#print axioms matrix_direction_open
end M3Native
