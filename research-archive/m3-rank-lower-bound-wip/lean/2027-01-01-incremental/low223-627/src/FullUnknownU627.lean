import ZeroUtest627
/-! Full unknown U rank: an extra normalized test yields rank one.
If either decisive parameter is nonzero, its support shares with
the old two atoms at most eight labels, contradicting native f3. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

def Uextra627 (j:Fin 21):Finset (Fin 21):={2,3,8,9,j}
def Uremain627 (j:Fin 21):Finset (Fin 21):=assigned627\Uextra627 j

theorem Utest_three_support627 {T:Tape730 (K:=K)} (P:ExactTable627 T)
    (p:Vec3 K) (hp:p≠0) (j:Fin 21) (hj:j=11∨j=12)
    (hx:p (if j=11 then 1 else 2)=0)
    (hA:Matrix.vecMulVec vec2 p∈testSpace T.rotate assigned627):False:=by
  classical
  let X:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec0 p0_627
  let Y:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec1 p1_627
  let Z:=Matrix.vecMulVec vec2 p
  let G:=Uremain627 j
  have hc:G.card≤8:=by rcases hj with rfl|rfl <;> decide
  have hX:X∈testSpace T.rotate G:=by
    intro i hi
    by_contra hn
    have hh:i∈A0set627:=by
      rw [←P.stations.A0];simpa only [X,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,p0_627] using hn
    apply hi
    have hm:A0set627⊆G:=by rcases hj with rfl|rfl <;> decide
    exact hm hh
  have hY:Y∈testSpace T.rotate G:=by
    intro i hi
    by_contra hn
    have hh:i∈A1set627:=by
      rw [←P.stations.A1];simpa only [Y,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,p1_627] using hn
    apply hi
    have hm:A1set627⊆G:=by rcases hj with rfl|rfl <;> decide
    exact hm hh
  have hZ:Z∈testSpace T.rotate G:=by
    intro i hi
    change T.alpha Z i=0
    by_cases hia:i∈assigned627
    · have hie:i∈Uextra627 j:=by
        by_contra! h
        exact hi (Finset.mem_sdiff.mpr ⟨hia,h⟩)
      simp [Uextra627] at hie
      rcases hie with rfl|rfl|rfl|rfl|rfl
      all_goals rcases hj with rfl|rfl
      all_goals simp only [MatrixTape.alpha,Z,MatrixTape.gamma,MatrixTape.rotate]
      all_goals rw [P.U _ (by decide)]
      all_goals simp [Utable627,Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
        vec0,vec1,vec2] at hx ⊢
      all_goals simp [hx]
    · exact hA i hia
  have hZn:Z≠0:=by
    intro hz;apply hp
    funext j
    have he:=congrFun (congrFun hz 2) j
    simpa [Z,Matrix.vecMulVec_apply,vec2] using he
  exact threeTestsContrad627 P.exact.rotate X Y Z 0 0 1 0
    (by simp [X,p0_627,Matrix.vecMulVec_apply,vec0])
    (by simp [X,p0_627,Matrix.vecMulVec_apply,vec0])
    (by simp [Y,p1_627,Matrix.vecMulVec_apply,vec1])
    (by simp [Y,p1_627,Matrix.vecMulVec_apply,vec1])
    hZn (by simp [Z,Matrix.vecMulVec_apply,vec2])
    (by simp [Z,Matrix.vecMulVec_apply,vec2]) G hc hX hY hZ

theorem full_unknown_U627 {T:Tape730 (K:=K)} (P:ExactTable627 T):
    7≤ Module.finrank K (labelSpan (K:=K) T.U unknown627):=by
  classical
  by_contra! h
  have hd:=unknown_supported_dim627 T.rotate
  change Module.finrank K (testSpace T.rotate assigned627)+
    Module.finrank K (labelSpan (K:=K) T.U unknown627)=9 at hd
  let X:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec0 p0_627
  let Y:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec1 p1_627
  obtain ⟨hX,hY⟩:=two_old_tests627 (T:=T.rotate) X Y
    (by rw [show activeSlice T.rotate X=A0set627 from P.stations.A0];decide)
    (by rw [show activeSlice T.rotate Y=A1set627 from P.stations.A1];decide)
  have hd3: 3≤ Module.finrank K (testSpace T.rotate assigned627):=by omega
  obtain ⟨A,hA,hAn,h0,h1⟩:=twoPivotNormalized627 (testSpace T.rotate assigned627)
    X Y 0 0 1 0
    (by simp [X,p0_627,Matrix.vecMulVec_apply,vec0])
    (by simp [X,p0_627,Matrix.vecMulVec_apply,vec0])
    (by simp [Y,p1_627,Matrix.vecMulVec_apply,vec1])
    (by simp [Y,p1_627,Matrix.vecMulVec_apply,vec1])
    hX hY (by exact hd3)
  obtain ⟨p,hp,hz8,hz5⟩:=unknown_Utest_shape627 P A hA h0 h1
  rw [hp] at hA hAn
  have hpn:p≠0:=by intro hz;exact hAn (by simp [hz])
  by_cases h5:P.p.z5=0
  · by_cases h8:P.p.z8=0
    · exact zero_Utest_impossible627 P p hpn h5 h8 hA
    · exact Utest_three_support627 P p hpn 11 (Or.inl rfl)
        (by simpa using (mul_eq_zero.mp hz8).resolve_left h8) hA
  · exact Utest_three_support627 P p hpn 12 (Or.inr rfl)
      (by simpa using (mul_eq_zero.mp hz5).resolve_left h5) hA

#print axioms Utest_three_support627
#print axioms full_unknown_U627
end M3Low627
