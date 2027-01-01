import H4ResponsePair
import HankelCommonImageTangent

/-! Explicit all-characteristic four normal coordinates in the
matched Hankel chart. No algebraic-closure assumption is needed
for this linear identity over the rational source field. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

def chainNormalizedNormal (F:Type*) [Field F] (k j:Fin 2):MatThree F:=
  ![![!![0,0,0;0,-1,0;1,0,0],!![0,1,0;-1,0,0;0,0,0]],
    ![!![0,0,0;0,0,-1;0,1,0],!![0,0,1;0,-1,0;0,0,0]]] k j

theorem chain_normal_gauge (r:Fin 7→Fin 3→F) (G:MatThree F) (c0 c1 c2:Fin 3→F) (k j:Fin 2):
    chainNormal r G c0 c1 c2 k j=chainRightGauge c0 c1 c2*chainNormalizedNormal F k j*G := by
  unfold chainNormal longPhysicalLin
  change (Matrix.of fun s p=>shortToLong k (if j=0 then shortPairVector c0 c1 else shortPairVector c1 c2) (p,s))*G=_
  congr 1
  ext p q
  fin_cases k <;> fin_cases j <;> fin_cases q <;>
    simp [shortToLong,shortPairVector,chainNormalizedNormal,chainRightGauge,Matrix.mul_apply,Fin.sum_univ_three]

private theorem h4_hankelMap_entry (y:Fin 5→F) (i j:Fin 3) :
    hankelMap F y i j = y ⟨i.val+j.val,by have hi:=i.isLt;have hj:=j.isLt;omega⟩ := rfl

theorem hankel_normal_sum_coordinates (N:MatThree F) (hN:N∈frobNormalBank (hankelBank F)):
    ∃ z:Fin 2→Fin 2→F,N.transpose=∑k:Fin 2,∑j:Fin 2,z k j • chainNormalizedNormal F k j := by
  have h(k:Fin 5):frobToDual N (hankelMap F (Pi.single k 1))=0:=
    (mem_frobNormalBank_all _ _).mp hN _ (by rw [←hankelMap_range];exact ⟨_,rfl⟩)
  have h0:N 0 0=0:=by simpa [frobToDual_apply_all,h4_hankelMap_entry,Fin.sum_univ_three,Pi.single_apply] using h 0
  have h1:N 0 1+N 1 0=0:=by simpa [frobToDual_apply_all,h4_hankelMap_entry,Fin.sum_univ_three,Pi.single_apply] using h 1
  have h2:N 0 2+N 1 1+N 2 0=0:=by simpa [frobToDual_apply_all,h4_hankelMap_entry,Fin.sum_univ_three,Pi.single_apply] using h 2
  have h3:N 1 2+N 2 1=0:=by simpa [frobToDual_apply_all,h4_hankelMap_entry,Fin.sum_univ_three,Pi.single_apply] using h 3
  have h4:N 2 2=0:=by simpa [frobToDual_apply_all,h4_hankelMap_entry,Fin.sum_univ_three,Pi.single_apply] using h 4
  refine ⟨![![N 0 2,N 1 0],![N 1 2,N 2 0]],?_⟩
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.transpose_apply,chainNormalizedNormal,Fin.sum_univ_two,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,h0,h4] <;>
    first | linear_combination h1 | linear_combination h2 | linear_combination h3 | ring

theorem chain_normal_spans_matched (r:Fin 7→Fin 3→F) (G:MatThree F) (c0 c1 c2:Fin 3→F)
    (N:MatThree F) (hN:N∈frobNormalBank (hankelBank F)):
    ∃z:Fin 2→Fin 2→F,chainRightGauge c0 c1 c2*N.transpose*G=
      ∑k:Fin 2,∑j:Fin 2,z k j • chainNormal r G c0 c1 c2 k j := by
  obtain ⟨z,hz⟩:=hankel_normal_sum_coordinates N hN
  refine ⟨z,?_⟩
  rw [hz,Matrix.mul_sum,Matrix.sum_mul]
  simp_rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,chain_normal_gauge]

set_option pp.fullNames true
#print axioms chain_normal_gauge
#print axioms hankel_normal_sum_coordinates
#print axioms chain_normal_spans_matched
end M3Integration
