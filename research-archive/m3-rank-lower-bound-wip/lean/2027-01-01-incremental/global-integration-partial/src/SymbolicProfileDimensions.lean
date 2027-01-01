import SymbolicFirstTestSpace
import ConductorRescaleDimension

/-! Exact dimensions and conductor basis at the rational generic
source. A comparison of independent polynomial opens shows that the
frozen profile is the actual symbolic dimension, not merely a
lower bound on the rational first-test bank. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Foundation M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def symbolicProfileFirstWord
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T) (j:Fin P.d):I→SourceField K :=
  fun i=>algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (P.firstPoly j (Sum.inl i))

theorem symbolic_profile_conductor_dim
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (P:FixedGenericProfile T):
    Module.finrank (SourceField K) ((symbolicTape T).conductorD (symbolicSource K))=P.d := by
  let F:=SourceField K
  let T':=symbolicTape T
  let eta:=symbolicSource K
  obtain ⟨q,p,hp,hnull,hOpen⟩:=polynomial_kernel_open (firstKernelPoly T)
  obtain ⟨x,hx⟩:=polynomial_open_nonempty (p*P.p) (mul_ne_zero hp P.hp)
  rw [map_mul] at hx
  obtain ⟨hli,hspan⟩:=hOpen x (mul_ne_zero_iff.mp hx).1
  have hh:=finrank_span_eq_card hli
  rw [hspan,Fintype.card_fin,(firstKernelWordEquiv h x).finrank_eq,(P.constant x (mul_ne_zero_iff.mp hx).2).1] at hh
  have he:Module.finrank F (symbolicMatrix (firstKernelPoly T)).mulVecLin.ker=
      Module.finrank F (T'.conductorD eta):=by
    rw [firstKernel_symbolic_matrix]
    exact (firstKernelWordEquiv (symbolicTape_exact h) eta).finrank_eq
  exact he.symm.trans hh.symm

theorem symbolic_profile_first_span
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (P:FixedGenericProfile T):
    Submodule.span (SourceField K) (Set.range (symbolicProfileFirstWord P))=
      (symbolicTape T).conductorD (symbolicSource K) := by
  let F:=SourceField K
  let D:=(symbolicTape T).conductorD (symbolicSource K)
  let W:=Submodule.span F (Set.range (symbolicProfileFirstWord P))
  have hdim:=symbolic_profile_conductor_dim h P
  have hle:W≤D:=by
    apply Submodule.span_le.mpr
    rintro w ⟨j,rfl⟩
    let y:ResponseUnknown I→F:=fun a=>algebraMap (MvPolynomial (Fin 3) K) F (P.firstPoly j a)
    have hker:y∈(symbolicMatrix (firstKernelPoly T)).mulVecLin.ker:=by
      apply LinearMap.mem_ker.mpr
      funext i
      have hh:=congrArg (algebraMap (MvPolynomial (Fin 3) K) F) (P.firstNull j i)
      simp only [map_sum,map_mul,map_zero] at hh
      exact hh
    rw [firstKernel_symbolic_matrix] at hker
    exact firstWord_of_polynomial_kernel (symbolicTape T) (symbolicSource K) y hker
  let B:I→Fin P.d→MvPolynomial (Fin 3) K:=fun i j=>P.firstPoly j (Sum.inl i)
  obtain ⟨p,hp,hOpen⟩:=polynomial_column_span_open B
  obtain ⟨x,hx⟩:=polynomial_open_nonempty (p*P.p) (mul_ne_zero hp P.hp)
  rw [map_mul] at hx
  have hRank:=hOpen x (mul_ne_zero_iff.mp hx).1
  have hspan:=P.firstSpans x (mul_ne_zero_iff.mp hx).2
  change Module.finrank K (Submodule.span K (Set.range (fun j:Fin P.d=>secondWord (fun i=>eval x (P.firstPoly j i)))))=
    Module.finrank F W at hRank
  rw [hspan,(P.constant x (mul_ne_zero_iff.mp hx).2).1] at hRank
  have hdim' : Module.finrank F D=P.d:=hdim
  exact Submodule.eq_of_le_of_finrank_le hle (by rw [hdim',←hRank])

theorem symbolic_profile_product_dim
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (P:FixedGenericProfile T):
    Module.finrank (SourceField K) ((symbolicTape T).conductorE (symbolicSource K))=P.e := by
  let F:=SourceField K
  let T':=symbolicTape T
  let eta:=symbolicSource K
  let a:Fin 3→I→F:=fun p i=>(T'.U i).mulVec eta p
  let b:=symbolicProfileFirstWord P
  have he:symbolicColumns (firstProductPoly T P.firstPoly)=(fun p:Fin 3×Fin P.d=>a p.1*b p.2):=by
    funext p i
    change algebraMap (MvPolynomial (Fin 3) K) F
      (physicalMaskPolynomial T i p.1*P.firstPoly p.2 (Sum.inl i))=_
    rw [map_mul,physicalMaskPolynomial_symbolic,physicalMaskPolynomial_eval]
    rfl
  have he':Submodule.span F (Set.range (symbolicColumns (firstProductPoly T P.firstPoly)))=T'.conductorE eta:=by
    rw [he,←productSpan_from_generators,literal_mask_basis_span T' eta,symbolic_profile_first_span h P]
    rfl
  obtain ⟨p,hp,hOpen⟩:=polynomial_column_span_open (firstProductPoly T P.firstPoly)
  obtain ⟨x,hx⟩:=polynomial_open_nonempty (p*P.p) (mul_ne_zero hp P.hp)
  rw [map_mul] at hx
  have hRank:=hOpen x (mul_ne_zero_iff.mp hx).1
  rw [first_product_poly_span T x P.firstPoly (P.firstSpans x (mul_ne_zero_iff.mp hx).2),
    (P.constant x (mul_ne_zero_iff.mp hx).2).2.1,he'] at hRank
  exact hRank.symm

set_option pp.fullNames true
#print axioms symbolic_profile_conductor_dim
#print axioms symbolic_profile_first_span
#print axioms symbolic_profile_product_dim
end M3Integration
