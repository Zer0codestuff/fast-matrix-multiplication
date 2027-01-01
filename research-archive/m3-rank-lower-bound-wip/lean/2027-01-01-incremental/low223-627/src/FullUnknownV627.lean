import ZeroVtest627
/-! Full unknown V rank, independently normalized against the two B atoms. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

def Vextra627 (j:Fin 21):Finset (Fin 21):={4,5,6,7,j}
def Vremain627 (j:Fin 21):Finset (Fin 21):=assigned627\Vextra627 j

theorem Vtest_three_support627 {T:Tape730 (K:=K)} (P:ExactTable627 T)
    (t:Vec3 K) (ht:t≠0) (j:Fin 21) (hj:j=11∨j=12)
    (hx:t (if j=11 then 1 else 0)=0)
    (hB:Matrix.vecMulVec t vec2∈testSpace T.rotate.rotate assigned627):False:=by
  classical
  let X:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec0 vec1
  let Y:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec1 vec0
  let Z:=Matrix.vecMulVec t vec2
  let G:=Vremain627 j
  have hc:G.card≤8:=by rcases hj with rfl|rfl <;> decide
  have hX:X∈testSpace T.rotate.rotate G:=by
    intro i hi
    by_contra hn
    have hh:i∈B0set627:=by
      rw [←P.stations.B0];simpa only [X,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,p0_627] using hn
    apply hi
    have hm:B0set627⊆G:=by rcases hj with rfl|rfl <;> decide
    exact hm hh
  have hY:Y∈testSpace T.rotate.rotate G:=by
    intro i hi
    by_contra hn
    have hh:i∈B1set627:=by
      rw [←P.stations.B1];simpa only [Y,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,p1_627] using hn
    apply hi
    have hm:B1set627⊆G:=by rcases hj with rfl|rfl <;> decide
    exact hm hh
  have hZ:Z∈testSpace T.rotate.rotate G:=by
    intro i hi
    change T.rotate.alpha Z i=0
    by_cases hia:i∈assigned627
    · have hie:i∈Vextra627 j:=by
        by_contra! h
        exact hi (Finset.mem_sdiff.mpr ⟨hia,h⟩)
      simp [Vextra627] at hie
      rcases hie with rfl|rfl|rfl|rfl|rfl
      all_goals rcases hj with rfl|rfl
      all_goals simp only [MatrixTape.alpha,MatrixTape.rotate,Z,MatrixTape.gamma]
      all_goals rw [P.V _ (by decide)]
      all_goals simp [Vtable627,Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
        vec0,vec1,vec2] at hx ⊢
      all_goals simp [hx]
    · exact hB i hia
  have hZn:Z≠0:=by
    intro hz;apply ht
    funext j
    have he:=congrFun (congrFun hz j) 2
    simpa [Z,Matrix.vecMulVec_apply,vec2] using he
  exact threeTestsContrad627 P.exact.rotate.rotate X Y Z 0 1 1 0
    (by simp [X,Matrix.vecMulVec_apply,vec0,vec1])
    (by simp [X,Matrix.vecMulVec_apply,vec0,vec1])
    (by simp [Y,Matrix.vecMulVec_apply,vec0,vec1])
    (by simp [Y,Matrix.vecMulVec_apply,vec0,vec1])
    hZn (by simp [Z,Matrix.vecMulVec_apply,vec2])
    (by simp [Z,Matrix.vecMulVec_apply,vec2]) G hc hX hY hZ

theorem full_unknown_V627 {T:Tape730 (K:=K)} (P:ExactTable627 T):
    7≤ Module.finrank K (labelSpan (K:=K) T.V unknown627):=by
  classical
  by_contra! h
  have hd:=unknown_supported_dim627 T.rotate.rotate
  change Module.finrank K (testSpace T.rotate.rotate assigned627)+
    Module.finrank K (labelSpan (K:=K) T.V unknown627)=9 at hd
  let X:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec0 vec1
  let Y:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec1 vec0
  obtain ⟨hX,hY⟩:=two_old_tests627 (T:=T.rotate.rotate) X Y
    (by rw [show activeSlice T.rotate.rotate X=B0set627 from P.stations.B0];decide)
    (by rw [show activeSlice T.rotate.rotate Y=B1set627 from P.stations.B1];decide)
  have hd3: 3≤ Module.finrank K (testSpace T.rotate.rotate assigned627):=by omega
  obtain ⟨B,hB,hBn,h1,h0⟩:=twoPivotNormalized627 (testSpace T.rotate.rotate assigned627)
    X Y 0 1 1 0
    (by simp [X,Matrix.vecMulVec_apply,vec0,vec1])
    (by simp [X,Matrix.vecMulVec_apply,vec0,vec1])
    (by simp [Y,Matrix.vecMulVec_apply,vec0,vec1])
    (by simp [Y,Matrix.vecMulVec_apply,vec0,vec1])
    hX hY (by exact hd3)
  obtain ⟨t,ht,hz7,hz10⟩:=unknown_Vtest_shape627 P B hB h0 h1
  rw [ht] at hB hBn
  have htn:t≠0:=by intro hz;exact hBn (by simp [hz])
  by_cases h7:P.p.z7=0
  · by_cases h10:P.p.z10=0
    · exact zero_Vtest_impossible627 P t htn h7 h10 hB
    · exact Vtest_three_support627 P t htn 11 (Or.inl rfl)
        (by simpa using (mul_eq_zero.mp hz10).resolve_left h10) hB
  · exact Vtest_three_support627 P t htn 12 (Or.inr rfl)
      (by simpa using (mul_eq_zero.mp hz7).resolve_left h7) hB

#print axioms Vtest_three_support627
#print axioms full_unknown_V627
end M3Low627
