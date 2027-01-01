import SixSelector627
/-! Local matrix-coordinate certificates of all four exact-six
selector guards. A single row coordinate separates both old overlaps
from both projected extra directions. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K]

theorem projected_nonmember627 (A B:M3Low223.Mat3 (K:=K)) (i j:Fin 3)
    (ha:A i j≠0) (hb:B i j=0):A∉K∙B:=by
  intro h
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  have he:=congrFun (congrFun hc i) j
  apply ha
  simpa [Matrix.smul_apply,smul_eq_mul,hb] using he.symm

noncomputable def sixA0_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):
    SixData627 (fiveA0_data627 C):=by
  classical
  let q:Vec3 K:=![C.p.z1,0,1]
  let proj:=fun i=>colProj730 q 2 ((T.reverse).V i)
  refine ⟨10,12,1,2,by decide,
    by change ({10,12}:Finset (Fin 21))={10,12};rfl,
    by change (1:Fin 21)∈B0set627;decide,
    by change (2:Fin 21)∈B0set627;decide,
    by decide,by change (10:Fin 21)∈C0set627;decide,
    by change (12:Fin 21)∈C2set627;decide,
    by change (1:Fin 21)∈C0set627;decide,
    by change (2:Fin 21)∈C2set627;decide,
    by change ∀l∈B0set627,l∈C0set627→l=1;decide,
    by change ∀l∈B0set627,l∈C2set627→l=2;decide,
    by decide,by decide,?_,?_,?_⟩
  · change LinearIndependent K (![proj 10,proj 12]:Fin 2→M3Low223.Mat3 (K:=K))
    apply independent_pair_coordinates730 _ _ 1 2 0 2
    change crossCol q 2 1 2 (T.V 10).transpose*crossCol q 2 0 2 (T.V 12).transpose-
      crossCol q 2 0 2 (T.V 10).transpose*crossCol q 2 1 2 (T.V 12).transpose≠0
    rw [C.V 10 (by decide),C.V 12 (by decide)]
    simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
  · intro l hl
    simp at hl
    rcases hl with rfl|rfl
    · change proj 1∉K∙proj 10
      apply projected_nonmember627 _ _ 1 1
      · change crossCol q 2 1 1 (T.V 1).transpose≠0
        rw [C.V 1 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 2 1 1 (T.V 10).transpose=0
        rw [C.V 10 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
    · change proj 2∉K∙proj 10
      apply projected_nonmember627 _ _ 0 1
      · change crossCol q 2 0 1 (T.V 2).transpose≠0
        rw [C.V 2 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 2 0 1 (T.V 10).transpose=0
        rw [C.V 10 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
  · intro l hl
    simp at hl
    rcases hl with rfl|rfl
    · change proj 1∉K∙proj 12
      apply projected_nonmember627 _ _ 1 1
      · change crossCol q 2 1 1 (T.V 1).transpose≠0
        rw [C.V 1 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 2 1 1 (T.V 12).transpose=0
        rw [C.V 12 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
    · change proj 2∉K∙proj 12
      apply projected_nonmember627 _ _ 0 1
      · change crossCol q 2 0 1 (T.V 2).transpose≠0
        rw [C.V 2 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 2 0 1 (T.V 12).transpose=0
        rw [C.V 12 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]

noncomputable def sixA1_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):
    SixData627 (fiveA1_data627 C):=by
  classical
  let q:Vec3 K:=![0,C.p.z2,1]
  let proj:=fun i=>colProj730 q 2 ((T.reverse).V i)
  refine ⟨10,11,0,3,by decide,
    by change ({10,11}:Finset (Fin 21))={10,11};rfl,
    by change (0:Fin 21)∈B1set627;decide,
    by change (3:Fin 21)∈B1set627;decide,
    by decide,by change (10:Fin 21)∈C0set627;decide,
    by change (11:Fin 21)∈C1set627;decide,
    by change (0:Fin 21)∈C0set627;decide,
    by change (3:Fin 21)∈C1set627;decide,
    by change ∀l∈B1set627,l∈C0set627→l=0;decide,
    by change ∀l∈B1set627,l∈C1set627→l=3;decide,
    by decide,by decide,?_,?_,?_⟩
  · change LinearIndependent K (![proj 10,proj 11]:Fin 2→M3Low223.Mat3 (K:=K))
    apply independent_pair_coordinates730 _ _ 0 2 1 2
    change crossCol q 2 0 2 (T.V 10).transpose*crossCol q 2 1 2 (T.V 11).transpose-
      crossCol q 2 1 2 (T.V 10).transpose*crossCol q 2 0 2 (T.V 11).transpose≠0
    rw [C.V 10 (by decide),C.V 11 (by decide)]
    simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
  · intro l hl
    simp at hl
    rcases hl with rfl|rfl
    · change proj 0∉K∙proj 10
      apply projected_nonmember627 _ _ 0 0
      · change crossCol q 2 0 0 (T.V 0).transpose≠0
        rw [C.V 0 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 2 0 0 (T.V 10).transpose=0
        rw [C.V 10 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
    · change proj 3∉K∙proj 10
      apply projected_nonmember627 _ _ 1 0
      · change crossCol q 2 1 0 (T.V 3).transpose≠0
        rw [C.V 3 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 2 1 0 (T.V 10).transpose=0
        rw [C.V 10 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
  · intro l hl
    simp at hl
    rcases hl with rfl|rfl
    · change proj 0∉K∙proj 11
      apply projected_nonmember627 _ _ 0 0
      · change crossCol q 2 0 0 (T.V 0).transpose≠0
        rw [C.V 0 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 2 0 0 (T.V 11).transpose=0
        rw [C.V 11 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
    · change proj 3∉K∙proj 11
      apply projected_nonmember627 _ _ 1 0
      · change crossCol q 2 1 0 (T.V 3).transpose≠0
        rw [C.V 3 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 2 1 0 (T.V 11).transpose=0
        rw [C.V 11 (by decide)]
        simp [Vtable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]

noncomputable def sixB0_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):
    SixData627 (fiveB0_data627 C):=by
  classical
  let q:Vec3 K:=![-1,1,C.p.z3]
  let proj:=fun i=>colProj730 q 1 ((T.rotate.rotate).V i)
  refine ⟨10,12,0,5,by decide,
    by change ({10,12}:Finset (Fin 21))={10,12};rfl,
    by change (0:Fin 21)∈A0set627;decide,
    by change (5:Fin 21)∈A0set627;decide,
    by decide,by change (10:Fin 21)∈C0set627;decide,
    by change (12:Fin 21)∈C2set627;decide,
    by change (0:Fin 21)∈C0set627;decide,
    by change (5:Fin 21)∈C2set627;decide,
    by change ∀l∈A0set627,l∈C0set627→l=0;decide,
    by change ∀l∈A0set627,l∈C2set627→l=5;decide,
    by decide,by decide,?_,?_,?_⟩
  · change LinearIndependent K (![proj 10,proj 12]:Fin 2→M3Low223.Mat3 (K:=K))
    apply independent_pair_coordinates730 _ _ 0 2 2 2
    change crossCol q 1 0 2 (T.U 10)*crossCol q 1 2 2 (T.U 12)-
      crossCol q 1 2 2 (T.U 10)*crossCol q 1 0 2 (T.U 12)≠0
    rw [C.U 10 (by decide),C.U 12 (by decide)]
    simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
  · intro l hl
    simp at hl
    rcases hl with rfl|rfl
    · change proj 0∉K∙proj 10
      apply projected_nonmember627 _ _ 0 0
      · change crossCol q 1 0 0 (T.U 0)≠0
        rw [C.U 0 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 1 0 0 (T.U 10)=0
        rw [C.U 10 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
    · change proj 5∉K∙proj 10
      apply projected_nonmember627 _ _ 2 0
      · change crossCol q 1 2 0 (T.U 5)≠0
        rw [C.U 5 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 1 2 0 (T.U 10)=0
        rw [C.U 10 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
  · intro l hl
    simp at hl
    rcases hl with rfl|rfl
    · change proj 0∉K∙proj 12
      apply projected_nonmember627 _ _ 0 0
      · change crossCol q 1 0 0 (T.U 0)≠0
        rw [C.U 0 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 1 0 0 (T.U 12)=0
        rw [C.U 12 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
    · change proj 5∉K∙proj 12
      apply projected_nonmember627 _ _ 2 0
      · change crossCol q 1 2 0 (T.U 5)≠0
        rw [C.U 5 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 1 2 0 (T.U 12)=0
        rw [C.U 12 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]

noncomputable def sixB1_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):
    SixData627 (fiveB1_data627 C):=by
  classical
  let q:Vec3 K:=![-1,C.p.z4,1]
  let proj:=fun i=>colProj730 q 2 ((T.rotate.rotate).V i)
  refine ⟨10,11,1,4,by decide,
    by change ({10,11}:Finset (Fin 21))={10,11};rfl,
    by change (1:Fin 21)∈A1set627;decide,
    by change (4:Fin 21)∈A1set627;decide,
    by decide,by change (10:Fin 21)∈C0set627;decide,
    by change (11:Fin 21)∈C1set627;decide,
    by change (1:Fin 21)∈C0set627;decide,
    by change (4:Fin 21)∈C1set627;decide,
    by change ∀l∈A1set627,l∈C0set627→l=1;decide,
    by change ∀l∈A1set627,l∈C1set627→l=4;decide,
    by decide,by decide,?_,?_,?_⟩
  · change LinearIndependent K (![proj 10,proj 11]:Fin 2→M3Low223.Mat3 (K:=K))
    apply independent_pair_coordinates730 _ _ 0 2 1 2
    change crossCol q 2 0 2 (T.U 10)*crossCol q 2 1 2 (T.U 11)-
      crossCol q 2 1 2 (T.U 10)*crossCol q 2 0 2 (T.U 11)≠0
    rw [C.U 10 (by decide),C.U 11 (by decide)]
    simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
  · intro l hl
    simp at hl
    rcases hl with rfl|rfl
    · change proj 1∉K∙proj 10
      apply projected_nonmember627 _ _ 0 1
      · change crossCol q 2 0 1 (T.U 1)≠0
        rw [C.U 1 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 2 0 1 (T.U 10)=0
        rw [C.U 10 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
    · change proj 4∉K∙proj 10
      apply projected_nonmember627 _ _ 1 1
      · change crossCol q 2 1 1 (T.U 4)≠0
        rw [C.U 4 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 2 1 1 (T.U 10)=0
        rw [C.U 10 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
  · intro l hl
    simp at hl
    rcases hl with rfl|rfl
    · change proj 1∉K∙proj 11
      apply projected_nonmember627 _ _ 0 1
      · change crossCol q 2 0 1 (T.U 1)≠0
        rw [C.U 1 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 2 0 1 (T.U 11)=0
        rw [C.U 11 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
    · change proj 4∉K∙proj 11
      apply projected_nonmember627 _ _ 1 1
      · change crossCol q 2 1 1 (T.U 4)≠0
        rw [C.U 4 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]
      · change crossCol q 2 1 1 (T.U 11)=0
        rw [C.U 11 (by decide)]
        simp [Utable627,crossCol,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1,vec2,vecJ]

#print axioms sixA0_data627
#print axioms sixA1_data627
#print axioms sixB0_data627
#print axioms sixB1_data627
end M3Low627
