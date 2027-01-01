import CommonSourceCompletePack
import ConductorRescaleDimension
import PolynomialDenseSource

/-! The exact arbitrary-open common source is polynomially dense.
Its native numerical profile can be frozen using the symbolic
kernel and product-rank opens (normalization preserves dimensions). -/
noncomputable section
open Classical
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def NormalizedSourceAt (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) : Prop :=
  ∃ (c:I→K) (u0:Fin 3→K),(∀ i,c i≠0)∧
    Nonempty (LowAtomNormalizedSource (T.rescaleU c) eta u0)

theorem normalized_source_polynomially_dense
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) : PolynomiallyDense (NormalizedSourceAt T) := by
  intro p hp
  obtain ⟨eta,c,u0,hc,he,src,_⟩:=exists_lowAtom_profile_source_with_open hm hi hAtoms p hp
  exact ⟨eta,he,c,u0,hc,src⟩

structure FixedGenericProfile (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) where
  d:Nat
  e:Nat
  t:Nat
  firstPoly:Fin d→ResponseUnknown I→MvPolynomial (Fin 3) K
  secondPoly:Fin t→ResponseUnknown I→MvPolynomial (Fin 3) K
  p:MvPolynomial (Fin 3) K
  hp:p≠0
  firstNull:∀ k i,∑ j,firstKernelPoly T i j*firstPoly k j=0
  secondNull:∀ k i,∑ j,secondKernelPoly T i j*secondPoly k j=0
  constant:∀ eta,eval eta p≠0→
    Module.finrank K (T.conductorD eta)=d∧
    Module.finrank K (T.conductorE eta)=e∧
    Module.finrank K (T.secondZ eta)=t
  firstSpans:∀ eta,eval eta p≠0→
    Submodule.span K (Set.range fun k:Fin d=>secondWord (fun j=>eval eta (firstPoly k j)))=
      T.conductorD eta
  secondSpans:∀ eta,eval eta p≠0→
    LinearIndependent K (fun k:Fin t=>fun j=>eval eta (secondPoly k j))∧
    Submodule.span K (Set.range fun k:Fin t=>fun j=>eval eta (secondPoly k j))=
      (specializedMatrix (secondKernelPoly T) eta).mulVecLin.ker

theorem fixed_generic_profile
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) :
    Nonempty (FixedGenericProfile T) := by
  obtain ⟨d,e,q,p,hp,hnull,hOpen⟩:=first_product_dimension_open h
  obtain ⟨r,s,hs,hnull',hOpen'⟩:=polynomial_kernel_open (secondKernelPoly T)
  let t:=Module.finrank (PolyFraction (Fin 3) K) (symbolicMatrix (secondKernelPoly T)).mulVecLin.ker
  refine ⟨⟨d,e,t,q,r,p*s,mul_ne_zero hp hs,hnull,hnull',?_ ,?_ ,?_⟩⟩
  · intro eta hη
    rw [map_mul] at hη
    obtain ⟨hd,he,hspan⟩:=hOpen eta (mul_ne_zero_iff.mp hη).1
    obtain ⟨hLI,hspan'⟩:=hOpen' eta (mul_ne_zero_iff.mp hη).2
    have hh:=finrank_span_eq_card hLI
    rw [Fintype.card_fin,hspan',(secondKernelWordEquiv h eta).finrank_eq] at hh
    exact ⟨hd,he,hh⟩
  · intro eta hη
    rw [map_mul] at hη
    exact (hOpen eta (mul_ne_zero_iff.mp hη).1).2.2
  · intro eta hη
    rw [map_mul] at hη
    exact hOpen' eta (mul_ne_zero_iff.mp hη).2

theorem FixedGenericProfile.normalized_dimensions
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (eta:Fin 3→K) (hη:eval eta P.p≠0) (c:I→K) (hc:∀i,c i≠0) :
    Module.finrank K ((T.rescaleU c).conductorD eta)=P.d∧
    Module.finrank K ((T.rescaleU c).conductorE eta)=P.e∧
    Module.finrank K ((T.rescaleU c).secondZ eta)=P.t := by
  obtain ⟨hd,he,ht⟩:=P.constant eta hη
  obtain ⟨hd',he',ht'⟩:=conductor_rescale_dimensions T eta c hc
  exact ⟨hd'.trans hd,he'.trans he,ht'.trans ht⟩

theorem FixedGenericProfile.dense_source
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1) :
    PolynomiallyDense (fun eta=>NormalizedSourceAt T eta∧eval eta P.p≠0) :=
  polynomial_dense_restrict _ (normalized_source_polynomially_dense hm hi hAtoms) P.p P.hp

set_option pp.fullNames true
#print axioms normalized_source_polynomially_dense
#print axioms fixed_generic_profile
#print axioms FixedGenericProfile.normalized_dimensions
#print axioms FixedGenericProfile.dense_source
end M3Integration
