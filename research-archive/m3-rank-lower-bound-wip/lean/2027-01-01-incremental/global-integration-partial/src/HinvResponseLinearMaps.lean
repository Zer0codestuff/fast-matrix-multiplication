import HinvNodeResponse
import PolynomialDirections

/-! The coordinate response columns are precisely a bank of
linear maps from the four-dimensional native normal space.
A two-dimensional bank with identically singular evaluation has
a common projected output line. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor
variable {F:Type*} [Field F]

def coordinateResponseLin (v:Fin 4×Fin 2→F):(Fin 4→F)→ₗ[F](Fin 2→F) where
  toFun y i:=∑k:Fin 4,y k*v (k,i)
  map_add' x y:=by funext i;simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c x:=by funext i;simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem coordinateResponseLin_injective : Function.Injective (coordinateResponseLin (F:=F)) := by
  intro v w h
  funext j
  rcases j with ⟨k,i⟩
  have hh:=congrFun (congrArg (fun L:(Fin 4→F)→ₗ[F](Fin 2→F)=>L (Pi.single k 1)) h) i
  simpa [coordinateResponseLin,Pi.single_apply,ite_mul] using hh

theorem coordinate_response_eval {r:Fin 7→Fin 3→F} {G:MatThree F}
    (C:HinvCoordinateChart r G) (v:Fin 4×Fin 2→F) (y:Fin 4→F):
    coordinateResponseLin v y=responseAtNormal C.N C.B (C.B.equivFun.symm y) v := by
  funext i
  change (∑k:Fin 4,y k*v (k,i))=∑k:Fin 4,C.B.repr (C.B.equivFun.symm y) k*v (k,i)
  congr 1
  funext k
  have he:=congrFun (C.B.equivFun.apply_symm_apply y) k
  exact congrArg (fun z:F=>z*v (k,i)) he.symm

theorem chart_frame_column_coordinates {r:Fin 7→Fin 3→F} {G:MatThree F}
    (C:HinvCoordinateChart r G) (b:Fin 2→Fin 4×Fin 2→F) (y:Fin 4→F) (j:Fin 2):
    (chartResponseFrame C b y).col j=coordinateResponseLin (b j) y := by
  rw [coordinate_response_eval C]
  rfl

theorem frame_identically_singular_common_output {r:Fin 7→Fin 3→F} {G:MatThree F}
    (C:HinvCoordinateChart r G) (b:Fin 2→Fin 4×Fin 2→F)
    (hB:LinearIndependent F b) (hDet:∀y,(chartResponseFrame C b y).det=0):
    ∃v:Fin 2→F,v≠0∧∀ z∈Submodule.span F (Set.range b),∀y,
      coordinateResponseLin z y∈F∙v := by
  let L:=coordinateResponseLin (b 0)
  let M:=coordinateResponseLin (b 1)
  have hL:L≠0:=by
    intro hz
    apply hB.ne_zero 0
    exact coordinateResponseLin_injective (hz.trans (by ext y i;simp [coordinateResponseLin]))
  have hProp:∀y:Fin 4→F,crossProp (L y) (M y):=by
    intro y i j
    have hh:=hDet y
    rw [Matrix.det_fin_two,sub_eq_zero] at hh
    have he:∀i j,chartResponseFrame C b y i j=coordinateResponseLin (b j) y i:=by
      intro i j
      exact congrFun (chart_frame_column_coordinates C b y j) i
    rw [he,he,he,he] at hh
    fin_cases i <;> fin_cases j <;> first | rfl | exact hh | exact hh.symm | simpa [L,M,mul_comm] using hh | simpa [L,M,mul_comm] using hh.symm
  rcases pointwise_dependent_maps L M hL hProp with ⟨a,ha⟩|⟨v,hv,hline⟩
  · have he:b 1=a • b 0:=by
      apply coordinateResponseLin_injective
      change M=coordinateResponseLin (a • b 0)
      rw [ha]
      change a • coordinateResponseLin (b 0)=_
      ext y i
      simp [coordinateResponseLin,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,mul_left_comm]
    have hLI:LinearIndependent F (![b 0,b 1]:Fin 2→Fin 4×Fin 2→F):=by
      convert hB using 1
      funext i
      fin_cases i <;>rfl
    exact False.elim ((LinearIndependent.pair_iff' (hLI.ne_zero 0)).mp hLI a he.symm)
  · refine ⟨v,hv,?_⟩
    intro z hz y
    let f:(Fin 4×Fin 2→F)→ₗ[F](Fin 2→F):={
      toFun z:=coordinateResponseLin z y
      map_add' v w:=by funext i;simp [coordinateResponseLin,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' c v:=by funext i;simp [coordinateResponseLin,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,mul_left_comm] }
    have hle:Submodule.span F (Set.range b)≤(F∙v).comap f:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change f (b j)∈F∙v
      fin_cases j
      · exact (hline y).1
      · exact (hline y).2
    exact hle hz

set_option pp.fullNames true
#print axioms coordinateResponseLin_injective
#print axioms coordinate_response_eval
#print axioms chart_frame_column_coordinates
#print axioms frame_identically_singular_common_output
end M3Integration
