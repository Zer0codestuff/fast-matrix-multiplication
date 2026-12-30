import NativePencilRegular
import MMRank.GenericMatrixDirections
import NativeFourFull
/-! An invertible native test can be chosen simultaneously with every
nonzero restricted coefficient; no finiteness-of-field assumption beyond
the infinite field required for the generic choice. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor MvPolynomial
variable {K P Q I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [DecidableEq P] [Fintype Q] [Fintype I]

noncomputable def testLine (A B : Matrix P P K) : Matrix P P (MvPolynomial Unit K) :=
  Matrix.of (fun p q=>MvPolynomial.C (A p q)+MvPolynomial.X ()*MvPolynomial.C (B p q))

theorem testLine_eval_det (A B : Matrix P P K) (t:K) :
    MvPolynomial.eval (fun _=>t) (testLine A B).det=(A+t • B).det := by
  rw [RingHom.map_det]
  congr 1
  ext p q
  simp [testLine,Matrix.map_apply,MvPolynomial.eval_C,MvPolynomial.eval_X,smul_eq_mul]

theorem testLine_form_eval {V:Type*} [AddCommGroup V] [Module K V]
    (f:V→ₗ[K]K) (A B:V) (t:K) :
    MvPolynomial.eval (fun _ : Unit=>t)
      (MvPolynomial.C (f A)+MvPolynomial.X ()*MvPolynomial.C (f B))=f (A+t • B) := by
  simp [smul_eq_mul]

theorem regular_generic_coeff_nonzero (T : MatrixTape K P Q P I) (G : Finset I)
    (E : Submodule K (Matrix P P K)) (hn:∀ i∈G,coeffForm T E i≠0)
    (hreg : ∃ A:E,A.val.det≠0) :
    ∃ C : E,C.val.det≠0 ∧ ∀ i∈G,coeffForm T E i C≠0 := by
  classical
  obtain ⟨A,hA⟩:=hreg
  obtain ⟨B,hB⟩:=generic_coeff_nonzero T G E hn
  let f : Option ↥G→MvPolynomial Unit K := fun i=>match i with
    | none => (testLine A.val B.val).det
    | some j => MvPolynomial.C (coeffForm T E j A)+
      MvPolynomial.X ()*MvPolynomial.C (coeffForm T E j B)
  have hf : ∀ i,f i≠0 := by
    intro i he
    cases i with
    | none =>
      have hz := congrArg (MvPolynomial.eval (fun _ : Unit=>(0:K))) he
      simp only [f, testLine_eval_det,zero_smul,add_zero,map_zero] at hz
      exact hA hz
    | some j =>
      have h0 := congrArg (MvPolynomial.eval (fun _ : Unit=>(0:K))) he
      have h1 := congrArg (MvPolynomial.eval (fun _ : Unit=>(1:K))) he
      simp [f] at h0
      simp [f] at h1
      rw [h0,zero_add] at h1
      exact hB j j.property h1
  obtain ⟨x,hx⟩:=MMRank.exists_eval_all_ne_zero f hf
  let C:=A+x () • B
  have he : x=(fun _ : Unit=>x ()) := by funext u; cases u; rfl
  refine ⟨C,?_,?_⟩
  · have hn := hx none
    rw [he] at hn
    simpa [f,C,testLine_eval_det] using hn
  · intro j hj
    have hn := hx (some ⟨j,hj⟩)
    rw [he] at hn
    simpa [f,C,testLine_form_eval] using hn

#print axioms regular_generic_coeff_nonzero
end M3Native
