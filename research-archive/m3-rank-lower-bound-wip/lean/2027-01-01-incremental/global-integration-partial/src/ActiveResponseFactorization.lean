import ActiveResponseSpace

/-! Exact coordinate factorization of active normal responses with
their native inactive-bank-valued coefficients. This supplies the
physical bridge to the n16/n17 small response matrix obstructions. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def activeResponseWordLin (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (G:Finset I) (a:I→Fin 3→K) (L:Submodule K (MatThree K)) (p:Fin 3) :
    L→ₗ[K]activeResponseSpace T G a L where
  toFun X:=⟨activeResponseWord T G a X.val p,Submodule.subset_span ⟨(X,p),rfl⟩⟩
  map_add' X Y:=by
    apply Subtype.ext
    funext i
    change (T.V i.val).mulVec ((X.val+Y.val).mulVec (a i.val)) p=
      (T.V i.val).mulVec (X.val.mulVec (a i.val)) p+(T.V i.val).mulVec (Y.val.mulVec (a i.val)) p
    rw [Matrix.add_mulVec,Matrix.mulVec_add,Pi.add_apply]
  map_smul' c X:=by
    apply Subtype.ext
    funext i
    change (T.V i.val).mulVec ((c • X.val).mulVec (a i.val)) p=c*
      (T.V i.val).mulVec (X.val.mulVec (a i.val)) p
    rw [Matrix.smul_mulVec,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]

def activeResponseMatrix (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (G:Finset I) (a:I→Fin 3→K) (L:Submodule K (MatThree K)) {d:Nat}
    (B:Basis (Fin d) K (activeResponseSpace T G a L)) :
    L→ₗ[K]Matrix (Fin 3) (Fin d) K where
  toFun X p q:=B.repr (activeResponseWordLin T G a L p X) q
  map_add' X Y:=by
    ext p q
    simp [map_add,Matrix.add_apply,Finsupp.add_apply] <;> rfl
  map_smul' c X:=by
    ext p q
    simp [map_smul,Matrix.smul_apply,Finsupp.smul_apply] <;> rfl

theorem activeResponseMatrix_expansion
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (G:Finset I) (a:I→Fin 3→K) (L:Submodule K (MatThree K)) {d:Nat}
    (B:Basis (Fin d) K (activeResponseSpace T G a L))
    (X:L) (p:Fin 3) :
    ∑ j:Fin d,(activeResponseMatrix T G a L B X p j) • B j=activeResponseWordLin T G a L p X :=
  B.sum_repr _

def activeResponseSandwichToNormal
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (G:Finset I) (a b:I→Fin 3→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (L:Submodule K (MatThree K)) (hW:∀ i∉G,T.W i∈L) (q:Fin 3) :
    activeResponseSpace T G a L→ₗ[K]L :=
  ((activeResponseSandwichMap T G b q).domRestrict _).codRestrict L
    (fun z=>activeResponseSandwich_mem_normal T hT G a b hU L hW q z.property)

theorem activeResponseSandwich_coordinate
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (G:Finset I) (a b:I→Fin 3→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (L:Submodule K (MatThree K)) (hW:∀ i∉G,T.W i∈L) {d:Nat}
    (B:Basis (Fin d) K (activeResponseSpace T G a L)) (X:L) (p q:Fin 3) :
    ∑ j:Fin d,(activeResponseMatrix T G a L B X p j) •
      (activeResponseSandwichToNormal T hT G a b hU L hW q (B j))=
      activeResponseSandwichToNormal T hT G a b hU L hW q (activeResponseWordLin T G a L p X) := by
  have hh:=congrArg (activeResponseSandwichToNormal T hT G a b hU L hW q)
    (activeResponseMatrix_expansion T G a L B X p)
  simpa only [map_sum,map_smul] using hh

theorem activeResponseSandwich_exact
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (G:Finset I) (a b:I→Fin 3→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (L:Submodule K (MatThree K)) (hW:∀ i∉G,T.W i∈L) (X:L) (p q:Fin 3) :
    (activeResponseSandwichToNormal T hT G a b hU L hW q (activeResponseWordLin T G a L p X)).val=
      ∑ i∈G,(T.V i*X.val*T.U i) p q • T.W i := by
  change (∑ i:{i // i∈G},((T.V i.val).mulVec (X.val.mulVec (a i.val)) p) • (b i.val q • T.W i.val))=_
  rw [←Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>((T.V i).mulVec (X.val.mulVec (a i)) p) • (b i q • T.W i))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hU i hi,Matrix.mul_assoc,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,Matrix.vecMulVec_apply,smul_smul]

set_option pp.fullNames true
#print axioms activeResponseWordLin
#print axioms activeResponseMatrix
#print axioms activeResponseMatrix_expansion
#print axioms activeResponseSandwich_coordinate
#print axioms activeResponseSandwich_exact
end M3Integration
