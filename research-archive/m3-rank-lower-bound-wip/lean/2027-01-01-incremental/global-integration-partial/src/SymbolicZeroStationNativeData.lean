import SymbolicZeroStationFinite
import RationalNativeQuartic
import SymbolicFixedLine


/-! Native rational Hankel data for the exact generic zero-station
critical profile, combining both finite and many-group branches.
The five native tests are linearly independent and lie in the
physical first conductor. No extra generic source choice remains. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def symbolicZeroStationWord {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (P:FixedGenericProfile T) (hd:P.d=3) : I→Fin 3→SourceField K:=
  symbolicColumns (profileFirstPoly3 P hd)

theorem symbolicZeroStationWord_range
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T) (hd:P.d=3) :
    (evalBank (symbolicZeroStationWord P hd)).range≤(symbolicTape T).conductorD (symbolicSource K) := by
  let F:=SourceField K
  let d:=symbolicZeroStationWord P hd
  have hw(q:Fin 3):(fun i=>d i q)∈(symbolicTape T).conductorD (symbolicSource K) := by
    let k:=Fin.cast hd.symm q
    let y:ResponseUnknown I→F:=fun a=>algebraMap (MvPolynomial (Fin 3) K) F (P.firstPoly k a)
    have hker:y∈(symbolicMatrix (firstKernelPoly T)).mulVecLin.ker:=by
      apply LinearMap.mem_ker.mpr
      funext i
      have hh:=congrArg (algebraMap (MvPolynomial (Fin 3) K) F) (P.firstNull k i)
      simp only [map_sum,map_mul,map_zero] at hh
      exact hh
    rw [firstKernel_symbolic_matrix] at hker
    exact firstWord_of_polynomial_kernel (symbolicTape T) (symbolicSource K) y hker
  rintro w ⟨x,rfl⟩
  have he:evalBank d x=∑ q:Fin 3,x q • (fun i=>d i q):=by
    funext i
    simp [evalBank,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun q _=>Submodule.smul_mem _ _ (hw q))

structure RationalZeroStationData (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) where
  n:Nat
  hn:7≤n
  A:(Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K)
  B:(Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K)
  t:Fin n→SourceField K
  g:I→Fin n
  w:I→SourceField K
  C:Fin 5→MatThree (SourceField K)
  r:Fin 7→Fin 3→SourceField K
  ht:Function.Injective t
  hact:∀ j:Fin n,∃ i:I,g i=j∧w i≠0
  hC:∀ p,(symbolicTape T).gamma (C p)=conicWord g w t p
  hCm:∀ p,C p∈(symbolicTape T).physicalE (symbolicSource K)
  hCI:LinearIndependent (SourceField K) C
  hHankel:∀ j q,Matrix.vecMul (RationalConic.gaugeDualRows A q) (C j)=r (RationalConic.quarticRowIndex j q)

theorem symbolic_zeroStation_native_data
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hnone:∀ G:Finset I,¬ CAtom T G)
    (hd:P.d=3) (he:P.e=5) :
    ∃ S:RationalZeroStationData T,∀ i,
      Matrix.vecMulVec (((symbolicTape T).U i).mulVec (symbolicSource K)) (symbolicZeroStationWord P hd i)=
        S.w i • Matrix.vecMulVec (S.A (binaryQuadratic 1 (S.t (S.g i)))) (S.B (binaryQuadratic 1 (S.t (S.g i)))) := by
  let F:=SourceField K
  let η:=symbolicSource K
  let T':=symbolicTape T
  let d:=symbolicZeroStationWord P hd
  let n:Nat:=(RationalConic.projectiveGroups (symbolicZeroStationDyad P hd)).card
  have hn:7≤n:=symbolic_zeroStation_group_ge_seven P hm hi hnone hd he
  obtain ⟨A,B,t,g,w,ht,hact,hchart⟩:=symbolic_zeroStation_many_chart P hm hi hnone hd he hn
  have hA(i:I):symbolicColumns (fun p j=>physicalMaskPolynomial T j p) i=(T'.U i).mulVec η := by
    funext p
    change algebraMap (MvPolynomial (Fin 3) K) F (physicalMaskPolynomial T i p)=_
    rw [physicalMaskPolynomial_symbolic,physicalMaskPolynomial_eval]
  have hdyad(i:I):Matrix.vecMulVec ((T'.U i).mulVec η) (d i)=w i •
      Matrix.vecMulVec (A (binaryQuadratic 1 (t (g i)))) (B (binaryQuadratic 1 (t (g i)))) := by
    rw [←hA]
    exact hchart i
  have hD:=symbolicZeroStationWord_range P hd
  have hT:=symbolicTape_exact hm.1
  obtain ⟨C,hCm,hC⟩:=RationalConic.native_quartic_words T' hT η d hD g w t A B hdyad
  have hCI:=RationalConic.conic_native_coefficients_independent T' g w t ht (by omega:5≤n) hact C hC
  obtain ⟨r,hr⟩:=RationalConic.native_quartic_hankel_rows T' hT η (symbolicSource_ne_zero K) d hD g w t A B hdyad C hC
  exact ⟨⟨n,hn,A,B,t,g,w,C,r,ht,hact,hC,hCm,hCI,hr⟩,hdyad⟩

set_option pp.fullNames true
#print axioms symbolicZeroStationWord_range
#print axioms symbolic_zeroStation_native_data
end M3Integration
