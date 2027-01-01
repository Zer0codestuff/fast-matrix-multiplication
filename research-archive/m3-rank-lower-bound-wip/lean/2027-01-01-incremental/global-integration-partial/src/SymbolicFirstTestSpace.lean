import SymbolicNativeTape
import DenseNormalizedSource

/-! The symbolic physical first test bank has the frozen generic
dimension. No claim about arbitrary extension kernels is needed:
the literal native representatives map injectively to the
symbolic polynomial product columns, whose rank is exact. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def symbolicFirstCoordinates {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (P:FixedGenericProfile T) (k:Fin P.d) : ResponseUnknown I→SourceField K :=
  fun i=>algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (P.firstPoly k i)

def symbolicFirstTests {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (P:FixedGenericProfile T) (k:Fin P.d) (p:Fin 3) : MatThree (SourceField K) :=
  secondBank (symbolicFirstCoordinates P k) p

def symbolicFirstBank {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (P:FixedGenericProfile T) : Submodule (SourceField K) (MatThree (SourceField K)) :=
  Submodule.span _ (Set.range fun j:Fin 3×Fin P.d=>symbolicFirstTests P j.2 j.1)

theorem symbolicFirstTests_gamma
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T) (k:Fin P.d)
    (p:Fin 3) :
    (symbolicTape T).gamma (symbolicFirstTests P k p)=
      symbolicColumns (firstProductPoly T P.firstPoly) (p,k) := by
  funext i
  have hh:=symbolic_first_rep_of_poly T (P.firstPoly k) (P.firstNull k) p i
  change (symbolicTape T).gamma (symbolicFirstTests P k p) i=
    ((symbolicTape T).U i).mulVec (symbolicSource K) p*
      algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (P.firstPoly k (Sum.inl i)) at hh
  rw [hh]
  change _=algebraMap (MvPolynomial (Fin 3) K) (SourceField K)
    (physicalMaskPolynomial T i p*P.firstPoly k (Sum.inl i))
  rw [map_mul,physicalMaskPolynomial_symbolic,physicalMaskPolynomial_eval]

theorem symbolicFirstBank_le_physicalE
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T) :
    symbolicFirstBank P≤(symbolicTape T).physicalE (symbolicSource K) := by
  apply Submodule.span_le.mpr
  rintro C ⟨⟨p,k⟩,rfl⟩
  let y:=symbolicFirstCoordinates P k
  have hker:y∈(symbolicMatrix (firstKernelPoly T)).mulVecLin.ker:=by
    apply LinearMap.mem_ker.mpr
    funext j
    have hh:=congrArg (algebraMap (MvPolynomial (Fin 3) K) (SourceField K)) (P.firstNull k j)
    simp only [map_sum,map_mul,map_zero] at hh
    exact hh
  rw [firstKernel_symbolic_matrix] at hker
  have hD:=firstWord_of_polynomial_kernel (symbolicTape T) (symbolicSource K) y hker
  have hh:=symbolic_first_rep_of_poly T (P.firstPoly k) (P.firstNull k) p
  change (symbolicTape T).gamma (symbolicFirstTests P k p)∈(symbolicTape T).conductorE (symbolicSource K)
  rw [show (symbolicTape T).gamma (symbolicFirstTests P k p)=
    (symbolicTape T).maskLin (symbolicSource K) (Pi.single p 1)*secondWord y from by
      funext i
      change (symbolicTape T).gamma (symbolicFirstTests P k p) i=(symbolicTape T).maskLin (symbolicSource K) (Pi.single p 1) i*secondWord y i
      rw [(symbolicTape T).maskLin_dot,single_dotProduct,one_mul]
      exact hh i]
  exact mul_mem_productSpan ⟨_,rfl⟩ hD

theorem symbolicFirstBank_dimension
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1) :
    Module.finrank (SourceField K) (symbolicFirstBank P)=P.e := by
  let F:=SourceField K
  let U:=symbolicTape T
  have hmap:(symbolicFirstBank P).map U.gammaLin=
      Submodule.span F (Set.range (symbolicColumns (firstProductPoly T P.firstPoly))) := by
    rw [symbolicFirstBank,Submodule.map_span,←Set.range_comp]
    have hh:(U.gammaLin ∘ fun j:Fin 3×Fin P.d=>symbolicFirstTests P j.2 j.1)=symbolicColumns (firstProductPoly T P.firstPoly):=by
      funext x
      exact symbolicFirstTests_gamma P x.2 x.1
    rw [hh]
  have he:Module.finrank F (symbolicFirstBank P)=
      Module.finrank F ((symbolicFirstBank P).map U.gammaLin) :=
    (Submodule.equivMapOfInjective U.gammaLin (symbolicTape_exact hm.1).gammaLin_injective _).finrank_eq
  rw [he,hmap]
  obtain ⟨q,hq,hOpen⟩:=polynomial_column_span_open (firstProductPoly T P.firstPoly)
  obtain ⟨eta,hη,hg⟩:=P.dense_source hm hi hAtoms q hq
  have hh:=hOpen eta hη
  rw [first_product_poly_span T eta P.firstPoly (P.firstSpans eta hg.2)] at hh
  exact hh.symm.trans (P.constant eta hg.2).2.1

set_option pp.fullNames true
#print axioms symbolicFirstTests_gamma
#print axioms symbolicFirstBank_le_physicalE
#print axioms symbolicFirstBank_dimension
end M3Integration
