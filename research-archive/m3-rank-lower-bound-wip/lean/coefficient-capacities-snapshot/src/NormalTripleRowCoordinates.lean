import NormalTripleMatchingKernel
import NormalDoubleComplement
/-! Physical test row coordinates in an arbitrary basis, with explicit
reciprocal columns. This is a linear equivalence, not a basis change of a
partially restricted computational tape. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K:Type*} [Field K]

theorem dual_three_rows (r:Fin 3→Fin 3→K) (hr:LinearIndependent K r) :
    ∃ a:Fin 3→Fin 3→K,∀ i j,dotProduct (r i) (a j)=if i=j then 1 else 0 := by
  classical
  have hspan:Submodule.span K (Set.range r)=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hr,Fintype.card_fin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  let B:=Module.Basis.mk hr (by rw [hspan])
  have hap (j:Fin 3):∃ v:Fin 3→K,dotLin v=B.coord j:=dotLin_surjective _
  choose a ha using hap
  refine ⟨a,?_⟩
  intro i j
  change dotProduct (r i) (a j)=_
  rw [dotProduct_comm]
  change dotLin (a j) (r i)=_
  rw [ha]
  have hBi:B i=r i:=by simp [B]
  rw [← hBi,Module.Basis.coord_apply,Module.Basis.repr_self]
  simp [Finsupp.single_apply,eq_comm]

def rowCoordinates (a:Fin 3→Fin 3→K) :
    Matrix (Fin 3) (Fin 3) K→ₗ[K]RowTriple (Fin 3→K) :=
  (rightApply (S:=Fin 3) (a 0)).prod ((rightApply (S:=Fin 3) (a 1)).prod (rightApply (S:=Fin 3) (a 2)))

theorem rowCoordinates_apply (a:Fin 3→Fin 3→K) (C:Matrix (Fin 3) (Fin 3) K) :
    rowCoordinates a C=(C.mulVec (a 0),C.mulVec (a 1),C.mulVec (a 2)):=rfl

theorem rowCoordinates_outer (r a:Fin 3→Fin 3→K)
    (hdual:∀ i j,dotProduct (r i) (a j)=if i=j then 1 else 0) (v:Fin 3→K) (i:Fin 3) :
    rowCoordinates a (Matrix.vecMulVec v (r i))=
      (if i=0 then (v,0,0) else if i=1 then (0,v,0) else (0,0,v)) := by
  rw [rowCoordinates_apply,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec]
  simp only [hdual]
  fin_cases i <;> simp [op_smul_eq_smul]

theorem rowCoordinates_bijective (r a:Fin 3→Fin 3→K)
    (hdual:∀ i j,dotProduct (r i) (a j)=if i=j then 1 else 0):Function.Bijective (rowCoordinates a) := by
  have hs:Function.Surjective (rowCoordinates a):=by
    intro x
    refine ⟨Matrix.vecMulVec x.1 (r 0)+Matrix.vecMulVec x.2.1 (r 1)+Matrix.vecMulVec x.2.2 (r 2),?_⟩
    rw [map_add,map_add,rowCoordinates_outer r a hdual,rowCoordinates_outer r a hdual,rowCoordinates_outer r a hdual]
    simp
  have hd:Module.finrank K (Matrix (Fin 3) (Fin 3) K)=Module.finrank K (RowTriple (Fin 3→K)):=by
    simp [Module.finrank_matrix,Module.finrank_prod]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs,hs⟩

noncomputable def rowCoordinatesEquiv (r a:Fin 3→Fin 3→K)
    (hdual:∀ i j,dotProduct (r i) (a j)=if i=j then 1 else 0):
    Matrix (Fin 3) (Fin 3) K≃ₗ[K]RowTriple (Fin 3→K) :=
  LinearEquiv.ofBijective (rowCoordinates a) (rowCoordinates_bijective r a hdual)

theorem rowCoordinatesEquiv_apply (r a:Fin 3→Fin 3→K)
    (hdual:∀ i j,dotProduct (r i) (a j)=if i=j then 1 else 0) (C:Matrix (Fin 3) (Fin 3) K) :
    rowCoordinatesEquiv r a hdual C=(C.mulVec (a 0),C.mulVec (a 1),C.mulVec (a 2)):=rfl

theorem rowCoordinatesEquiv_first (r a:Fin 3→Fin 3→K)
    (hdual:∀ i j,dotProduct (r i) (a j)=if i=j then 1 else 0) (x y:Fin 3→K) :
    rowCoordinatesEquiv r a hdual (Matrix.vecMulVec x (r 0)+Matrix.vecMulVec y (r 1))=(x,y,0):=by
  change rowCoordinates a (Matrix.vecMulVec x (r 0)+Matrix.vecMulVec y (r 1))=_
  rw [map_add,rowCoordinates_outer r a hdual,rowCoordinates_outer r a hdual]
  simp

theorem rowCoordinatesEquiv_second (r a:Fin 3→Fin 3→K)
    (hdual:∀ i j,dotProduct (r i) (a j)=if i=j then 1 else 0) (x y:Fin 3→K) :
    rowCoordinatesEquiv r a hdual (Matrix.vecMulVec x (r 0)+Matrix.vecMulVec y (r 2))=(x,0,y):=by
  change rowCoordinates a (Matrix.vecMulVec x (r 0)+Matrix.vecMulVec y (r 2))=_
  rw [map_add,rowCoordinates_outer r a hdual,rowCoordinates_outer r a hdual]
  simp

#print axioms dual_three_rows
#print axioms rowCoordinates_bijective
#print axioms rowCoordinatesEquiv_first
#print axioms rowCoordinatesEquiv_second
end M3Foundation
