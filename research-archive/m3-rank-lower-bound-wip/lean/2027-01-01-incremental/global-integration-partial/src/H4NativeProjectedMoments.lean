import H4NineMomentBank
import NonzeroProjectedGroupBank
import RationalDyadGauge

/-! Native projected quartic moments in the two moving physical
conic gauges. The exterior operation and Vandermonde reduction
apply over the rational source field without scalar closure. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

def alignedGroupRow {n:Nat} (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (f:Fin 3→F) (B:(Fin 3→F)≃ₗ[F](Fin 3→F)) (g:I→Fin n) (w sigma:I→F) (j:Fin n):Fin 3→F:=
    ∑i∈Finset.univ.filter (fun i=>g i=j),(w i*sigma i) • B ((T.V i).transpose.mulVec f)

theorem projected_native_quartic_group_identity {n:Nat}
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta f:Fin 3→F) (hfe:dotProduct f eta=0)
    (A B:(Fin 3→F)≃ₗ[F](Fin 3→F))
    (g:I→Fin n) (w sigma:I→F) (t:Fin n→F)
    (hA:∀i,w i≠0→(T.U i).mulVec eta=sigma i • A (affineQuad (t (g i))))
    (C:Fin 5→MatThree F) (hC:∀p,T.gamma (C p)=conicWord g w t p):
    ∀p:Fin 5,∑j:Fin n,(t j)^p.val • Matrix.vecMulVec (affineQuad (t j))
      (alignedGroupRow T f B g w sigma j)=0 := by
  intro p
  let E:=RationalConic.dyadGauge A.symm B
  have hh:=native_weighted_dyad T h (C p) eta f
  rw [hfe,zero_smul] at hh
  have hz:=congrArg E hh
  simp only [map_zero,weightedDyad,map_sum,map_smul,Pi.one_apply,mul_one] at hz
  simp only [E,RationalConic.dyadGauge_outer] at hz
  let z:I→MatThree F:=fun i=>T.gamma (C p) i • Matrix.vecMulVec (A.symm ((T.U i).mulVec eta)) (B ((T.V i).transpose.mulVec f))
  change ∑i,z i=0 at hz
  have hg(j:Fin n):∑i∈Finset.univ.filter (fun i=>g i=j),z i=
      (t j)^p.val • Matrix.vecMulVec (affineQuad (t j)) (alignedGroupRow T f B g w sigma j):=by
    ext r s
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,alignedGroupRow,Finset.sum_apply,Pi.smul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [z]
    have hij: g i=j:=(Finset.mem_filter.mp hi).2
    rw [hC]
    by_cases hw:w i=0
    · simp [conicWord,hw]
    · rw [hA i hw,map_smul,A.symm_apply_apply,hij]
      simp only [conicWord,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,hij]
      ring
  rw [←Finset.sum_fiberwise Finset.univ g z] at hz
  simpa only [hg] using hz

theorem projected_group_exterior_moments {n:Nat} (t:Fin n→F) (v:Fin n→Fin 3→F)
    (h:∀p:Fin 5,∑j:Fin n,(t j)^p.val • Matrix.vecMulVec (affineQuad (t j)) (v j)=0):
    (∑j,symGroupExterior (t j) (v j))=0∧(∑j,t j • symGroupExterior (t j) (v j))=0 := by
  constructor
  · funext ij
    rcases ij with ⟨i,j⟩
    have h0:=congrFun (congrFun (h 0) i) j
    have h1:=congrFun (congrFun (h 0) j) i
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Matrix.zero_apply,Fin.val_zero,pow_zero,one_mul] at h0 h1
    simp [symGroupExterior,Finset.sum_apply,Finset.sum_sub_distrib,h0,h1]
  · funext ij
    rcases ij with ⟨i,j⟩
    have h0:=congrFun (congrFun (h 1) i) j
    have h1:=congrFun (congrFun (h 1) j) i
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Matrix.zero_apply,Fin.val_one,pow_one] at h0 h1
    simp only [symGroupExterior,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_sub,Finset.sum_sub_distrib,mul_assoc]
    rw [show (∑k:Fin n,t k*(affineQuad (t k) i*v k j))=0 from h0,
      show (∑k:Fin n,t k*(affineQuad (t k) j*v k i))=0 from h1,sub_zero]

theorem projected_group_aligned_of_two_responders {n:Nat} (t:Fin n→F) (ht:Function.Injective t)
    (v:Fin n→Fin 3→F) (R:Finset (Fin n)) (hR:R.card≤2)
    (hPassive:∀j∉R,symGroupExterior (t j) (v j)=0)
    (h:∀p:Fin 5,∑j:Fin n,(t j)^p.val • Matrix.vecMulVec (affineQuad (t j)) (v j)=0):
    ∀j,v j=v j 0 • affineQuad (t j) := by
  obtain ⟨h0,h1⟩:=projected_group_exterior_moments t v h
  intro j
  exact affineExterior_zero_same_ray (t j) (v j) (two_exception_group_exterior_zero t ht v R hR hPassive h0 h1 j)

theorem h4_nine_or_fewer_projected_groups_impossible {n:Nat}
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta f theta:Fin 3→F) (hfe:dotProduct f eta=0) (hft:dotProduct f theta≠0)
    (A B:(Fin 3→F)≃ₗ[F](Fin 3→F))
    (g:I→Fin n) (w sigma:I→F) (t:Fin n→F) (ht:Function.Injective t) (hn:n≤9)
    (hA:∀i,w i≠0→(T.U i).mulVec eta=sigma i • A (affineQuad (t (g i))))
    (C:Fin 5→MatThree F) (hC:∀p,T.gamma (C p)=conicWord g w t p) (hCI:LinearIndependent F C)
    (L R:Finset (Fin n)) (hL:L.card≤4) (hR:R.card≤2)
    (hHigh:∀j∉L,∃ U:MatThree F,∀i,g i=j→w i≠0→T.U i=sigma i • U)
    (hPassive:∀j∉R,symGroupExterior (t j) (alignedGroupRow T f B g w sigma j)=0):False := by
  let v:=alignedGroupRow T f B g w sigma
  have hMom:=projected_native_quartic_group_identity T h eta f hfe A B g w sigma t hA C hC
  have hAlign:=projected_group_aligned_of_two_responders t ht v R hR hPassive hMom
  have hNine:∀p:Fin 5,∑j:Fin n,(t j)^p.val • Matrix.vecMulVec (affineQuad (t j)) (v j 0 • affineQuad (t j))=0:=by
    intro p
    simp_rw [←hAlign]
    exact hMom p
  have hZero:=aligned_nine_or_fewer_zero t ht hn (fun j=>v j 0) hNine
  have hv(j:Fin n):v j=0:=by rw [hAlign,hZero,zero_smul]
  apply field_high_groups_cannot_all_vanish T h f theta hft g w sigma t C hC hCI L hL hHigh
  intro j s
  have hsum:∑i∈Finset.univ.filter (fun i=>g i=j),(w i*sigma i) • (T.V i).transpose.mulVec f=0:=by
    apply B.injective
    rw [map_sum,map_zero]
    simp only [map_smul]
    exact hv j
  simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hsum s

set_option pp.fullNames true
#print axioms projected_native_quartic_group_identity
#print axioms projected_group_exterior_moments
#print axioms projected_group_aligned_of_two_responders
#print axioms h4_nine_or_fewer_projected_groups_impossible
end M3Integration
