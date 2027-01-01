import E630Proof08


/- Exact body of OmittedSelector630.lean; imports hoisted. -/
/-! Third normal to the active unknown U bank; its rank-one shape is
forced by five exact physical columns of the L slice. SOURCE DRAFT. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem normalized_selector_shape630 {T:Tape730 (K:=K)} (C:ExactTable630 T)
    (A:M3Low223.Mat3 (K:=K))
    (hA:A∈testSpace T.rotate (Finset.univ\activeUnknown630 T))
    (h0:A 0 1=0) (h1:A 1 0=0)
    (hx:sx630 T≠0) (hy:sy630 T≠0) (hz:sz630 T≠0):
    A=Matrix.vecMulVec (![A 0 2,A 1 2,A 1 2*C.p.z9]:Vec3 K) vec2:=by
  have hk:labelSpan (K:=K) T.U (activeUnknown630 T)≤LinearMap.ker (tracePairLin A):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change T.alpha A i.val=0
    exact hA i.val (by simp [i.property])
  have he(j:Fin 7):tracePairLin A (liftU630 ((actualSlice630 C).col j))=0:=
    LinearMap.mem_ker.mp (hk (sliceUspace_le630 C
      (lift_column_mem630 (actualSlice630 C) liftU630 j)))
  have e1:=he 1
  have e6:=he 6
  have e5:=he 5
  have e2:=he 2
  have e4:=he 4
  rw [lift_col_repr630 C 1] at e1
  simp [Uold630,U4c630,U11c630,U12c630,tracePairLin,Matrix.vecMulVec_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three,vec0,vec1,vec2] at e1
  have h00:A 0 0=0:=by first | exact e1 | linear_combination e1 | linear_combination -e1
  rw [lift_col_repr630 C 6] at e6
  simp [Uold630,U4c630,U11c630,U12c630,tracePairLin,Matrix.vecMulVec_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three,vec0,vec1,vec2,h00] at e6
  have hh20:sx630 T*A 2 0=0:=by
    first | linear_combination e6 | linear_combination -e6 | simpa [mul_comm] using e6
  have h20:A 2 0=0:=(mul_eq_zero.mp hh20).resolve_left hx
  rw [lift_col_repr630 C 5] at e5
  simp only [C.U 11 (by decide)] at e5
  simp [Uold630,U4c630,U11c630,U12c630,Utable630,tracePairLin,Matrix.vecMulVec_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three,vec0,vec1,vec2,h00,h20] at e5
  have hh21:sy630 T*A 2 1=0:=by
    first | linear_combination e5 | linear_combination -e5 | simpa [mul_comm] using e5
  have h21:A 2 1=0:=(mul_eq_zero.mp hh21).resolve_left hy
  rw [lift_col_repr630 C 2] at e2
  simp only [C.U 4 (by decide),C.U 11 (by decide)] at e2
  simp [Uold630,U4c630,U11c630,U12c630,Utable630,tracePairLin,Matrix.vecMulVec_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three,vec0,vec1,vec2,h1,h21] at e2
  have h11:A 1 1=0:=by first | exact e2 | linear_combination e2 | linear_combination -e2
  rw [lift_col_repr630 C 4] at e4
  simp only [C.U 12 (by decide)] at e4
  simp [Uold630,U4c630,U11c630,U12c630,Utable630,tracePairLin,Matrix.vecMulVec_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three,vec0,vec1,vec2,h00,h20] at e4
  have hh22:sz630 T*(A 2 2-A 1 2*C.p.z9)=0:=by
    first | linear_combination e4 | linear_combination -e4
  have h22:A 2 2=A 1 2*C.p.z9:=sub_eq_zero.mp ((mul_eq_zero.mp hh22).resolve_left hz)
  ext a b;fin_cases a <;>fin_cases b <;>
    simp [Matrix.vecMulVec_apply,vec2,h0,h1,h00,h20,h21,h11,h22]

def terminalKnown630:Finset (Fin 21):={2,5,6,7,8,9}

structure OmittedSelector630 {T:Tape730 (K:=K)} (C:ExactTable630 T) where
  h:Fin 21
  hUnknown:h∈unknown627
  theta:Vec3 K
  thetaNZ:theta≠0
  hz:theta 2=theta 1*C.p.z9
  hactive:T.alpha (Matrix.vecMulVec theta vec2) h≠0
  hzero:∀i∉insert h terminalKnown630,T.alpha (Matrix.vecMulVec theta vec2) i=0

theorem omitted_selector_exists630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    Nonempty (OmittedSelector630 C):=by
  classical
  obtain ⟨hx,hy,hz,h7,hu,hv,hk⟩:=slice_profile630 C
  let G:=activeUnknown630 T
  have hG:G⊆unknown627:=activeUnknown_subset630 T
  have hc:(unknown627\G).card=1:=by
    have hg7:G.card=7:=h7
    rw [Finset.card_sdiff_of_subset hG,unknown627_card,hg7]
  obtain ⟨h,hh⟩:=Finset.card_eq_one.mp hc
  have hmem:h∈unknown627\G:=by rw [hh];simp
  have hU:h∈unknown627:=(Finset.mem_sdiff.mp hmem).1
  let S:=testSpace T.rotate (Finset.univ\G)
  have heDim:=normalTests_finrank (labelSpan (K:=K) T.U G)
  have hNormal:normalTests (labelSpan (K:=K) T.U G)=S:=
    normalTests_eq_testSpace627 T.rotate G
  rw [hNormal] at heDim
  simp only [Fintype.card_fin] at heDim
  change Module.finrank K S+Module.finrank K (labelSpan (K:=K) T.U G)=9 at heDim
  have huG:Module.finrank K (labelSpan (K:=K) T.U G)=6:=hu
  have hS:2<Module.finrank K S:=by
    have he:Module.finrank K S+6=9:=by rw [←huG];exact heDim
    omega
  let X:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec0 p0_630
  let Y:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec vec1 p1_630
  have hx0:X 0 1=1:=by simp [X,p0_630,Matrix.vecMulVec_apply,vec0]
  have hxy:X 1 0=0:=by simp [X,p0_630,Matrix.vecMulVec_apply,vec0]
  have hyx:Y 0 1=0:=by simp [Y,p1_630,Matrix.vecMulVec_apply,vec1]
  have hy0:Y 1 0=1:=by simp [Y,p1_630,Matrix.vecMulVec_apply,vec1]
  have hXS:activeSlice T.rotate X=A0set630:=C.stations.A0
  have hYS:activeSlice T.rotate Y=A1set630:=C.stations.A1
  have hX:X∈S:=testSpace_of_support630 (by
    rw [hXS];intro i hi
    apply Finset.mem_sdiff.mpr;refine ⟨Finset.mem_univ _,?_⟩
    intro hg
    exact (Finset.mem_sdiff.mp (hG hg)).2 ((show A0set630⊆assigned627 by decide) hi))
  have hY:Y∈S:=testSpace_of_support630 (by
    rw [hYS];intro i hi
    apply Finset.mem_sdiff.mpr;refine ⟨Finset.mem_univ _,?_⟩
    intro hg
    exact (Finset.mem_sdiff.mp (hG hg)).2 ((show A1set630⊆assigned627 by decide) hi))
  obtain ⟨A,hA,hAn,h0,h1⟩:=twoPivotNormalized627 S X Y 0 1 1 0 hx0 hxy hyx hy0 hX hY hS
  have hactive:T.alpha A h≠0:=by
    intro hzero
    have hAnn:A∈testSpace T.rotate assigned627:=by
      intro i hi
      have hiU:i∈unknown627:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
      by_cases hg:i∈G
      · exact hA i (by simp [hg])
      · have hm:i∈unknown627\G:=Finset.mem_sdiff.mpr ⟨hiU,hg⟩
        rw [hh] at hm
        have hei:i=h:=Finset.mem_singleton.mp hm
        exact hei.symm▸hzero
    -- A third normalized nonzero test on the eight unknown labels is impossible.
    have hdim:=unknown_supported_dim627 T.rotate
    change Module.finrank K (testSpace T.rotate assigned627)+
      Module.finrank K (labelSpan (K:=K) T.U unknown627)=9 at hdim
    rw [unknown_U_rank630 C] at hdim
    obtain ⟨hX',hY'⟩:=two_old_tests627 (T:=T.rotate) X Y (by rw [hXS];decide) (by rw [hYS];decide)
    have hli:=extend_two_axes730 X Y A (twoPivotIndependent627 X Y 0 1 1 0 hx0 hxy hyx hy0)
      (twoPivotOutside627 X Y A 0 1 1 0 hx0 hxy hyx hy0 hAn h0 h1)
    have hs:Submodule.span K (Set.range (![X,Y,A]:Fin 3→M3Low223.Mat3 (K:=K)))≤testSpace T.rotate assigned627:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      fin_cases j <;>assumption
    have hthree:=Submodule.finrank_mono hs
    rw [finrank_span_eq_card hli,Fintype.card_fin] at hthree
    have hbad:3+7≤9:=calc
      _ ≤ Module.finrank K (testSpace T.rotate assigned627)+7 := Nat.add_le_add_right hthree 7
      _ =9:=hdim
    omega
  have hshape:=normalized_selector_shape630 C A hA h0 h1 hx hy hz
  let theta:Vec3 K:=![A 0 2,A 1 2,A 1 2*C.p.z9]
  have htheta:theta≠0:=by intro he;apply hAn;rw [hshape,show (![A 0 2,A 1 2,A 1 2*C.p.z9]:Vec3 K)=theta from rfl,he,Matrix.zero_vecMulVec]
  have hEq:A=Matrix.vecMulVec theta vec2:=hshape
  refine ⟨⟨h,hU,theta,htheta,by rfl,by rw [←hEq];exact hactive,?_⟩⟩
  intro i hi
  rw [←hEq]
  by_cases hiU:i∈unknown627
  · have hg:i∈G:=by
      by_contra hn
      have hm:i∈unknown627\G:=Finset.mem_sdiff.mpr ⟨hiU,hn⟩
      rw [hh] at hm
      exact hi (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hm)))
    exact hA i (by simp [hg])
  · have hi13:i.val<13:=Nat.lt_of_not_ge (fun hn=>hiU ((mem_unknown627 i).mpr hn))
    have hii:i=0∨i=1∨i=3∨i=4∨i=10∨i=11∨i=12:=by
      have hn:i≠h∧i∉terminalKnown630:=by simpa using hi
      have hn':i≠2∧i≠5∧i≠6∧i≠7∧i≠8∧i≠9:=by simpa [terminalKnown630] using hn.2
      omega
    rw [hEq]
    rcases hii with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate]
    all_goals rw [C.U _ (by decide)]
    all_goals simp [Utable630,Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
      vec0,vec1,vec2,theta] <;>ring

#print axioms normalized_selector_shape630
#print axioms omitted_selector_exists630
end M3Low630
