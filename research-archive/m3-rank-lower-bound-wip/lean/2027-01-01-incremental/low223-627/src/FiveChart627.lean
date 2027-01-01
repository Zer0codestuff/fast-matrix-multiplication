import PlaneFiveSelect627
/-! Exact two-extra W projection bases, all chart parameters allowed. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K]

noncomputable def fiveA0_data627 {T:Tape730 (K:=K)} (P:ExactTable627 T):
    FiveData627 (planeA0_data627 P):=by
  classical
  let q:Vec3 K:=![P.p.z1,0,1]
  refine ⟨q,2,1,by simp [q],by simp [planeA0_data627,vec1],?_,{10,12},by change ({1,2,8,10,12}:Finset (Fin 21))=B0set627∪{10,12}; decide,by change Disjoint B0set627 ({10,12}:Finset (Fin 21)); decide,?_⟩
  · change (T.V 6).transpose=Matrix.vecMulVec q vec0
    rw [P.V 6 (by decide)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Vtable627,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1]
  · change LinearIndependent K (fun i:{j // j∈({10,12}:Finset (Fin 21))}=>colProj730 vec1 1 (T.U i.val).transpose)
    apply projected1012_transfer627 (fun i:Fin 21=>colProj730 vec1 1 (T.U i).transpose)
    apply independent_pair_coordinates730 _ _ 2 0 2 2
    change crossCol vec1 1 2 0 (T.U 10).transpose*crossCol vec1 1 2 2 (T.U 12).transpose-crossCol vec1 1 2 2 (T.U 10).transpose*crossCol vec1 1 2 0 (T.U 12).transpose≠0
    rw [P.U 10 (by decide),P.U 12 (by decide)]
    simp [Utable627,Matrix.transpose_vecMulVec,colProj730,LinearMap.coe_mk,crossCol,colProj_outer730,Matrix.transpose_apply,Matrix.of_apply,Function.swap,Matrix.vecMulVec_apply,vec0,vec1,vec2]

noncomputable def fiveA1_data627 {T:Tape730 (K:=K)} (P:ExactTable627 T):
    FiveData627 (planeA1_data627 P):=by
  classical
  let q:Vec3 K:=![0,P.p.z2,1]
  refine ⟨q,2,0,by simp [q],by simp [planeA1_data627,vec0],?_,{10,11},by change ({0,3,9,10,11}:Finset (Fin 21))=B1set627∪{10,11}; decide,by change Disjoint B1set627 ({10,11}:Finset (Fin 21)); decide,?_⟩
  · change (T.V 7).transpose=Matrix.vecMulVec q vec1
    rw [P.V 7 (by decide)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Vtable627,Matrix.transpose_apply,Matrix.vecMulVec_apply,q,vec0,vec1]
  · change LinearIndependent K (fun i:{j // j∈({10,11}:Finset (Fin 21))}=>colProj730 vec0 0 (T.U i.val).transpose)
    apply projected1011_transfer627 (fun i:Fin 21=>colProj730 vec0 0 (T.U i).transpose)
    apply independent_pair_coordinates730 _ _ 2 0 2 1
    change crossCol vec0 0 2 0 (T.U 10).transpose*crossCol vec0 0 2 1 (T.U 11).transpose-crossCol vec0 0 2 1 (T.U 10).transpose*crossCol vec0 0 2 0 (T.U 11).transpose≠0
    rw [P.U 10 (by decide),P.U 11 (by decide)]
    simp [Utable627,Matrix.transpose_vecMulVec,colProj730,LinearMap.coe_mk,crossCol,colProj_outer730,Matrix.transpose_apply,Matrix.of_apply,Function.swap,Matrix.vecMulVec_apply,vec0,vec1,vec2]

noncomputable def fiveB0_data627 {T:Tape730 (K:=K)} (P:ExactTable627 T):
    FiveData627 (planeB0_data627 P):=by
  classical
  let q:Vec3 K:=![-1,1,P.p.z3]
  refine ⟨q,1,0,by simp [q],by simp [planeB0_data627,vec0],?_,{10,12},by change ({0,5,6,10,12}:Finset (Fin 21))=A0set627∪{10,12}; decide,by change Disjoint A0set627 ({10,12}:Finset (Fin 21)); decide,?_⟩
  · exact P.U 8 (by decide)
  · change LinearIndependent K (fun i:{j // j∈({10,12}:Finset (Fin 21))}=>colProj730 vec0 0 (T.V i.val))
    apply projected1012_transfer627 (fun i:Fin 21=>colProj730 vec0 0 (T.V i))
    apply independent_pair_coordinates730 _ _ 2 1 2 0
    change crossCol vec0 0 2 1 (T.V 10)*crossCol vec0 0 2 0 (T.V 12)-crossCol vec0 0 2 0 (T.V 10)*crossCol vec0 0 2 1 (T.V 12)≠0
    rw [P.V 10 (by decide),P.V 12 (by decide)]
    simp [Vtable627,colProj730,LinearMap.coe_mk,crossCol,colProj_outer730,Matrix.transpose_apply,Matrix.of_apply,Function.swap,Matrix.vecMulVec_apply,vec0,vec1,vec2,vecJ]

noncomputable def fiveB1_data627 {T:Tape730 (K:=K)} (P:ExactTable627 T):
    FiveData627 (planeB1_data627 P):=by
  classical
  let q:Vec3 K:=![-1,P.p.z4,1]
  refine ⟨q,2,1,by simp [q],by simp [planeB1_data627,vec1],?_,{10,11},by change ({1,4,7,10,11}:Finset (Fin 21))=A1set627∪{10,11}; decide,by change Disjoint A1set627 ({10,11}:Finset (Fin 21)); decide,?_⟩
  · exact P.U 9 (by decide)
  · change LinearIndependent K (fun i:{j // j∈({10,11}:Finset (Fin 21))}=>colProj730 vec1 1 (T.V i.val))
    apply projected1011_transfer627 (fun i:Fin 21=>colProj730 vec1 1 (T.V i))
    apply independent_pair_coordinates730 _ _ 2 0 2 1
    change crossCol vec1 1 2 0 (T.V 10)*crossCol vec1 1 2 1 (T.V 11)-crossCol vec1 1 2 1 (T.V 10)*crossCol vec1 1 2 0 (T.V 11)≠0
    rw [P.V 10 (by decide),P.V 11 (by decide)]
    simp [Vtable627,colProj730,LinearMap.coe_mk,crossCol,colProj_outer730,Matrix.transpose_apply,Matrix.of_apply,Function.swap,Matrix.vecMulVec_apply,vec0,vec1,vec2,vecJ]

#print axioms fiveA0_data627
#print axioms fiveA1_data627
#print axioms fiveB0_data627
#print axioms fiveB1_data627
end M3Low627
