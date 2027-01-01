import PolynomialDyadSymbolicMDS
import ZeroStationPolynomialGround
import RationalGroupAffineData
import SymbolicNativeTape

/-! Rational quartic chart for the zero-station generic profile in
the many-group case. All coordinates and gauges are in the rational
source field itself. The chart cannot accidentally depend on an
inseparable algebraic-closure extension. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def symbolicZeroStationDyad {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (P:FixedGenericProfile T) (hd:P.d=3) (i:I) : MatThree (SourceField K) :=
  Matrix.vecMulVec (symbolicColumns (fun p j=>physicalMaskPolynomial T j p) i)
    (symbolicColumns (profileFirstPoly3 P hd) i)

theorem symbolic_zeroStation_many_chart
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hnone:∀ G:Finset I,¬ CAtom T G)
    (hd:P.d=3) (he:P.e=5)
    (hn:7≤(RationalConic.projectiveGroups (symbolicZeroStationDyad P hd)).card) :
    let F:=SourceField K
    let n:Nat:=(RationalConic.projectiveGroups (symbolicZeroStationDyad P hd)).card
    ∃ A B:(Fin 3→F)≃ₗ[F](Fin 3→F),∃ t:Fin n→F,∃ g:I→Fin n,∃ w:I→F,
      Function.Injective t ∧ (∀ j:Fin n,∃ i:I,g i=j∧w i≠0) ∧
      (∀ i,symbolicZeroStationDyad P hd i=w i •
        Matrix.vecMulVec (A (binaryQuadratic 1 (t (g i)))) (B (binaryQuadratic 1 (t (g i))))) := by
  let F:=SourceField K
  let a:Fin 3→I→MvPolynomial (Fin 3) K:=fun p i=>physicalMaskPolynomial T i p
  let b:=profileFirstPoly3 P hd
  let W:=symbolicZeroStationDyad P hd
  let J:=RationalConic.ProjectiveGroup W
  let rep:=RationalConic.groupRepresentative W
  have hAct(j:J):W (rep j)≠0:=(RationalConic.groupRepresentative_spec W j).1
  have hDist(j k:J)(hjk:j≠k):W (rep k)∉F∙W (rep j):=RationalConic.dyadGroup_distinct W j k hjk
  have hCover(i:I):W i=0∨∃ j:J,W i∈F∙W (rep j) := by
    cases h:RationalConic.labelGroup W i with
    | none=>exact Or.inl ((RationalConic.labelGroup_none_iff W i).mp h)
    | some j=>exact Or.inr ⟨j,Submodule.mem_span_singleton.mpr
        ⟨RationalConic.labelWeight W i,(RationalConic.labelWeight_spec W i j h).2.symm⟩⟩
  have hEmpty:cAtoms T=∅:=by
    ext G
    simp [mem_cAtoms,hnone G]
  have hAt:(cAtoms T).card≤1:=by rw [hEmpty,Finset.card_empty];omega
  obtain ⟨hMA,hMB,hW⟩:=polynomial_dyad_symbolic_MDS a b rep _
    (P.dense_source hm hi hAt) (profileFirstPoly3_ground_data P hd he hm.1 hnone) hAct hDist hCover
  have hWspan:Module.finrank F (Submodule.span F (Set.range W))=5 := by
    rw [RationalConic.dyadGroup_span W]
    exact hW
  letI : Infinite (SourceField K):=Infinite.of_injective (sourceEmbedding K) (sourceEmbedding K).injective
  exact RationalConic.affine_group_data_of_many_MDS (symbolicColumns a) (symbolicColumns b)
    hMA hMB hWspan hn

set_option pp.fullNames true
#print axioms symbolic_zeroStation_many_chart
end M3Integration
