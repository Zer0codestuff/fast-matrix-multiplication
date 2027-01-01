import E630Proof05


/- Exact body of Slice630.lean; imports hoisted. -/
/-! Exact physical coordinate projection of the surviving eight-label
native L slice. SOURCE DRAFT, no rank assertion before compilation. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

def freeCoord630:Fin 7→Fin 3×Fin 3:=![(0,0),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2)]

def projSeven630 (M:M3Low223.Mat3 (K:=K)):Fin 7→K:=
  fun i=>M (freeCoord630 i).1 (freeCoord630 i).2

def sliceTest630:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec0 vec1

def sliceMatrix630 (p:Params630 K) (x y z:K):Matrix (Fin 7) (Fin 7) K:=
  ![![-1,-1,0,0,p.z5*(1+x),p.z5*(1+x),p.z5*(1+x)],
     ![0,0,0,0,x,1+x,x],
     ![0,0,-1,0,0,0,0],
     ![0,0,p.z6*(1+y),0,0,y,0],
     ![0,0,0,0,0,0,0],
     ![-p.z9*p.z7*z,0,0,0,-p.z9*z,0,0],
     ![p.z7*z,0,0,0,z,0,0]]

theorem gamma_sliceTest630 (T:Tape730 (K:=K)) (i:Fin 21):
    T.gamma sliceTest630 i=T.W i 1 0:=by
  simp [MatrixTape.gamma,sliceTest630,Matrix.trace,Matrix.mul_apply,Matrix.vecMulVec_apply,
    Fin.sum_univ_three,vec0,vec1]

theorem slice_matrix_eq630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    (∑k∈unknown627,T.gamma sliceTest630 k •
      Matrix.vecMulVec (projSeven630 (T.U k)) (projSeven630 (T.V k)))=
      sliceMatrix630 C.p (-T.gamma sliceTest630 10) (-T.gamma sliceTest630 11) (-T.gamma sliceTest630 12):=by
  classical
  ext i j
  have hn:=C.exact.rotate.rotate.alpha_slice (sliceTest630 (K:=K))
    (freeCoord630 i).1 (freeCoord630 i).2 (freeCoord630 j).1 (freeCoord630 j).2
  change (∑k:Fin 21,T.gamma sliceTest630 k *
      T.U k (freeCoord630 i).1 (freeCoord630 i).2 *
      T.V k (freeCoord630 j).1 (freeCoord630 j).2)=
    (if (freeCoord630 i).2=(freeCoord630 j).1 then
      sliceTest630 (freeCoord630 i).1 (freeCoord630 j).2 else 0) at hn
  have hd:Disjoint assigned627 unknown627:=Finset.disjoint_sdiff
  have hu:assigned627∪unknown627=(Finset.univ:Finset (Fin 21)):=by
    simp [unknown627,Finset.union_sdiff_of_subset]
  rw [←hu,Finset.sum_union hd] at hn
  have hAssigned:assigned627=({0,1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 21)):=by decide
  rw [hAssigned] at hn
  simp [Finset.sum_insert] at hn
  -- Expand actual literal entries, leaving own solo factors untouched only
  -- where their gamma is killed or their own scalar is explicitly retained.
  simp only [gamma_sliceTest630] at hn ⊢
  simp only [C.W 0 (by decide),C.W 1 (by decide),C.W 2 (by decide),C.W 3 (by decide),
      C.W 4 (by decide),C.W 5 (by decide),C.W 6 (by decide),C.W 7 (by decide),
      C.W 8 (by decide),C.W 9 (by decide)] at hn
  simp [Wtable630,Matrix.vecMulVec_apply,vec0,vec1,vec2,p0_630,p1_630] at hn
  simp only [C.U 0 (by decide),C.U 1 (by decide),C.U 2 (by decide),C.U 3 (by decide),
      C.U 4 (by decide),C.U 5 (by decide),C.U 10 (by decide),C.U 11 (by decide),C.U 12 (by decide),
      C.V 0 (by decide),C.V 1 (by decide),C.V 2 (by decide),C.V 3 (by decide),
      C.V 4 (by decide),C.V 5 (by decide),C.V 10 (by decide),C.V 11 (by decide),C.V 12 (by decide)] at hn
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,projSeven630]
  simp_rw [←mul_assoc]
  -- hn contains the exact projected unknown sum with identical order.
  fin_cases i <;> fin_cases j <;>
    simp [freeCoord630,sliceTest630,sliceMatrix630,Utable630,Vtable630,
      Matrix.vecMulVec_apply,vec0,vec1,vec2,vecJ] at hn ⊢ <;>
    first | linear_combination hn | linear_combination -hn

#print axioms gamma_sliceTest630
#print axioms slice_matrix_eq630
end M3Low630
