import FirstKernelPolynomial
import RationalTangentDerivation

/-! The original tape extends exactly to the rational source field.
Polynomial first/second nullvectors become native coefficient
representatives at the symbolic source, by direct evaluation of
their defining polynomial identities. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor MvPolynomial
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

abbrev SourceField (K:Type*) [Field K] := PolyFraction (Fin 3) K

def sourceEmbedding (K:Type*) [Field K] : K→+*SourceField K :=
  (algebraMap (MvPolynomial (Fin 3) K) (SourceField K)).comp MvPolynomial.C

def symbolicSource (K:Type*) [Field K] : Fin 3→SourceField K :=
  fun i=>algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (MvPolynomial.X i)

def symbolicTape (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) :
    MatrixTape (SourceField K) (Fin 3) (Fin 3) (Fin 3) I := T.map (sourceEmbedding K)

theorem symbolicTape_exact
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) : (symbolicTape T).BrentExact :=
  h.map _

theorem physicalMaskPolynomial_symbolic
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i:I) (p:Fin 3) :
    algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (physicalMaskPolynomial T i p)=
      eval (symbolicSource K) (physicalMaskPolynomial (symbolicTape T) i p) := by
  rw [physicalMaskPolynomial_eval]
  simp [physicalMaskPolynomial,symbolicTape,MatrixTape.map,sourceEmbedding,symbolicSource,Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem secondKernel_symbolic_matrix
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) :
    symbolicMatrix (secondKernelPoly T)=
      specializedMatrix (secondKernelPoly (symbolicTape T)) (symbolicSource K) := by
  ext a b
  change algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (secondKernelPoly T a b)=
    eval (symbolicSource K) (secondKernelPoly (symbolicTape T) a b)
  cases a with
  | inl a=>
    rcases a with ⟨i,p⟩
    cases b with
    | inl j=>by_cases he:i=j <;> simp [secondKernelPoly,he,physicalMaskPolynomial_symbolic]
    | inr b=>
      rcases b with ⟨k,s,q⟩
      by_cases he:p=k <;> simp [secondKernelPoly,he,symbolicTape,MatrixTape.map,sourceEmbedding]
  | inr a=>
    rcases a with ⟨p,s⟩
    cases b with
    | inl j=>simp [secondKernelPoly]
    | inr b=>
      rcases b with ⟨k,t,q⟩
      by_cases he:p=k∧s=t <;> simp [secondKernelPoly,he,symbolicSource]

theorem firstKernel_symbolic_matrix
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) :
    symbolicMatrix (firstKernelPoly T)=
      specializedMatrix (firstKernelPoly (symbolicTape T)) (symbolicSource K) := by
  ext a b
  rcases a with ⟨i,p⟩
  change algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (firstKernelPoly T (i,p) b)=
    eval (symbolicSource K) (firstKernelPoly (symbolicTape T) (i,p) b)
  cases b with
  | inl j=>by_cases h:i=j <;> simp [firstKernelPoly,h,physicalMaskPolynomial_symbolic]
  | inr b=>
    rcases b with ⟨k,s,q⟩
    by_cases h:p=k <;> simp [firstKernelPoly,h,symbolicTape,MatrixTape.map,sourceEmbedding]

theorem symbolic_second_rep_of_poly
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (x:ResponseUnknown I→MvPolynomial (Fin 3) K)
    (hnull:∀ i,∑ j,secondKernelPoly T i j*x j=0) :
    let y:ResponseUnknown I→SourceField K:=fun j=>algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (x j)
    (∀ p i,(symbolicTape T).beta (secondBank y p) i=((symbolicTape T).U i).mulVec (symbolicSource K) p*secondWord y i)∧
    (∀ p,(secondBank y p).mulVec (symbolicSource K)=0) := by
  let y:ResponseUnknown I→SourceField K:=fun j=>algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (x j)
  have hy:y∈(symbolicMatrix (secondKernelPoly T)).mulVecLin.ker:=by
    apply LinearMap.mem_ker.mpr
    funext i
    have hh:=congrArg (algebraMap (MvPolynomial (Fin 3) K) (SourceField K)) (hnull i)
    simp only [map_sum,map_mul,map_zero] at hh
    exact hh
  rw [secondKernel_symbolic_matrix] at hy
  exact (secondKernelPoly_eval_iff (symbolicTape T) (symbolicSource K) y).mp hy

theorem symbolic_first_rep_of_poly
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (x:ResponseUnknown I→MvPolynomial (Fin 3) K)
    (hnull:∀ i,∑ j,firstKernelPoly T i j*x j=0) :
    let y:ResponseUnknown I→SourceField K:=fun j=>algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (x j)
    ∀ p i,(symbolicTape T).gamma (secondBank y p) i=
      ((symbolicTape T).U i).mulVec (symbolicSource K) p*secondWord y i := by
  let y:ResponseUnknown I→SourceField K:=fun j=>algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (x j)
  have hy:y∈(symbolicMatrix (firstKernelPoly T)).mulVecLin.ker:=by
    apply LinearMap.mem_ker.mpr
    funext i
    have hh:=congrArg (algebraMap (MvPolynomial (Fin 3) K) (SourceField K)) (hnull i)
    simp only [map_sum,map_mul,map_zero] at hh
    exact hh
  rw [firstKernel_symbolic_matrix] at hy
  exact (firstKernelPoly_eval_iff (symbolicTape T) (symbolicSource K) y).mp hy

set_option pp.fullNames true
#print axioms symbolicTape_exact
#print axioms symbolic_second_rep_of_poly
#print axioms symbolic_first_rep_of_poly
end M3Integration
