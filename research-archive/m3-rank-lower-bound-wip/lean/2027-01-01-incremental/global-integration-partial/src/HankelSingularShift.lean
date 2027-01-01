import HankelNormalAvoidance
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Four or more pairwise distinct normalized response scalars on
a full Hankel normal space cannot all give physical factorizations.
A singular normal avoiding the scalar coincidence hyperplanes is
explicit; its cubic characteristic polynomial cannot have four roots. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open Module Polynomial
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

theorem hankel_normal_distinct_shift_impossible
    (lambda:J→Module.Dual K (frobNormalBank (hankelBank K)))
    (hlambda:Function.Injective lambda) (hJ:4≤Fintype.card J)
    (U V:J→MatThree K) (Z:frobNormalBank (hankelBank K)→MatThree K)
    (hResp:∀ j X,V j*X.val*U j=(lambda j X) • (1:MatThree K)+Z X) : False := by
  let L:=frobNormalBank (hankelBank K)
  let P:={ij:J×J // ij.1≠ij.2}
  let d:P→Module.Dual K L:=fun p=>lambda p.val.1-lambda p.val.2
  have hd(p:P):d p≠0:=fun he=>p.property (hlambda (sub_eq_zero.mp he))
  have hLift(p:P):∃ f:Module.Dual K (MatThree K),L.subtype.dualMap f=d p :=
    LinearMap.dualMap_surjective_of_injective L.subtype_injective _
  choose f hf using hLift
  have hnon(p:P):∃ N∈L,f p N≠0 := by
    have hx:∃ x:L,d p x≠0 := by
      by_contra! h
      apply hd p
      ext x
      exact h x
    obtain ⟨x,hx⟩:=hx
    refine ⟨x.val,x.property,?_⟩
    intro he
    apply hx
    have hh:=congrArg (fun q:Module.Dual K L=>q x) (hf p)
    exact hh.symm.trans he
  obtain ⟨N,hN,hdet,hfN⟩:=singular_hankel_normal_avoids_finite_linears f hnon
  let X:L:=⟨N,hN⟩
  have hinj:Function.Injective (fun j=>lambda j X) := by
    intro j k he
    by_contra hne
    let p:P:=⟨(j,k),hne⟩
    have hh:=congrArg (fun q:Module.Dual K L=>q X) (hf p)
    apply hfN p
    change f p N=(lambda j X-lambda k X) at hh
    change lambda j X=lambda k X at he
    rw [hh,he,sub_self]
  let p:=(-Z X).charpoly
  have hp:p≠0:=Matrix.charpoly_monic _ |>.ne_zero
  let S:=Finset.univ.image (fun j=>lambda j X)
  have hroot:S.val⊆p.roots := by
    intro t ht
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ht
    apply (Polynomial.mem_roots hp).mpr
    change (-Z X).charpoly.eval (lambda j X)=0
    rw [Matrix.eval_charpoly]
    have hh:=congrArg Matrix.det (hResp j X)
    simp only [Matrix.det_mul] at hh
    rw [show X.val=N from rfl,hdet,mul_zero,zero_mul] at hh
    simpa (disch:=assumption) [sub_neg_eq_add,Algebra.algebraMap_eq_smul_one,Matrix.smul_one_eq_diagonal] using hh.symm
  have h:=Polynomial.card_le_degree_of_subset_roots hroot
  rw [Finset.card_image_of_injective _ hinj,Finset.card_univ] at h
  have hdeg:p.natDegree=3:=by simp [p,Matrix.charpoly_natDegree_eq_dim]
  omega

set_option pp.fullNames true
#print axioms hankel_normal_distinct_shift_impossible
end M3Integration
