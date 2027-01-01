import BZeroSliceTransferPack


/- SOURCE R09ZeroLocalTransfer.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem zeroSlice_SR_ann (p q r:K) (x z:Test6 K) (hx:x∈testS) (hz:z∈testR):
    (zeroSliceLM p q r x).mulVec z=0:=by
  obtain ⟨hx3,hx4,hx5⟩:=(mem_testS x).mp hx
  obtain ⟨hz1,hz2,hz4,hz5⟩:=(mem_testR z).mp hz
  funext i;fin_cases i <;>simp [zeroSliceLM,zeroMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hx3,hx4,hx5,hz1,hz2,hz4,hz5]

theorem zeroSlice_Z_ann (p q r:K) (x z:Test6 K) (hx:rayZ x) (hz:z∈testR) (hq:q=1):
    (zeroSliceLM p q r x).mulVec z=0:=by
  obtain ⟨hx0,hx1,hx2,hx3,hx5⟩:=hx
  obtain ⟨hz1,hz2,hz4,hz5⟩:=(mem_testR z).mp hz
  subst q
  funext i;fin_cases i <;>simp [zeroSliceLM,zeroMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hx0,hx1,hx2,hx3,hx5,hz1,hz2,hz4,hz5]

theorem zeroSlice_pair_transfer (p q r:K) (hp:p≠0) (hq:q≠0) (hr:r≠0) (U V W:Bank9 K)
    (h:SliceModel U V W (zeroSliceLM p q r)):
    ∀b∈fullCode U,b≠0→(wordSupp b).card=2→b∉testCode U testR→
      b∈testCode U testS∨(∀z∈testCode W testR,b*z=0):=by
  rintro _ ⟨x,rfl⟩ h0 h2 hnR
  have hx0:x≠0:=by intro he;exact h0 (by rw [he,map_zero])
  have hlow:2≤(zeroSliceLM p q r x).rank:=by
    by_contra hn;exact hx0 (zeroSliceLM_no_rank_one p q r hp hq hr x (by omega))
  have hup:=slice_rank_le_wordSupp U V W _ h x
  rw [h2] at hup
  have hC:=zeroRankClass_of_rank_le_two p q r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hp hq hr hup
  rcases hC with hR|hL|hB|hB|hZ
  · exact False.elim (hnR ⟨x,(mem_testR x).mpr hR,rfl⟩)
  · exact Or.inl ⟨x,(mem_testS x).mpr ⟨hL.2.2.1,hL.2.2.2.1,hL.2.2.2.2⟩,rfl⟩
  · exact Or.inl ⟨x,(mem_testS x).mpr ⟨hB.2.2.1,hB.2.2.2.1,hB.2.2.2.2⟩,rfl⟩
  · exact Or.inl ⟨x,(mem_testS x).mpr ⟨hB.2.2.1,hB.2.2.2.1,hB.2.2.2.2⟩,rfl⟩
  · refine Or.inr ?_
    rintro _ ⟨z,hz,rfl⟩
    exact h.two_term_ann x z hlow h2 (zeroSlice_Z_ann p q r x z hZ.2 hz hZ.1)

theorem zeroSlice_Sann_guard (p q r:K) (hp:p≠0) (hq:q≠0) (hr:r≠0) (U V W:Bank9 K)
    (h:SliceModel U V W (zeroSliceLM p q r)):
    ∀s∈testCode U testS,s≠0→(wordSupp s).card=2→¬∀z∈testCode V testR,s*z=0:=by
  rintro _ ⟨x,hx,rfl⟩ hx0 h2 hzero
  have h0:x≠0:=by intro he;exact hx0 (by rw [he,map_zero])
  obtain ⟨hx3,hx4,hx5⟩:=(mem_testS x).mp hx
  have hrows (j:Fin 6) (hj:j=0∨j=3) (k:Fin 6):(zeroSliceLM p q r x) j k=0:=by
    have hh:=hzero (testEval V (e6 j)) ⟨e6 j,e6_mem_testR j hj,rfl⟩
    rw [h.exactSlice]
    apply Finset.sum_eq_zero
    intro i hi
    have ht:=congrFun hh i
    rw [Pi.mul_apply,eval_basis_test] at ht
    simp [ht]
  have hF:q*x 1-x 2=0:=by simpa [zeroSliceLM,zeroMatrix,hx3,hx4,hx5] using hrows 0 (Or.inl rfl) 5
  have hG:x 1-x 0=0:=by simpa [zeroSliceLM,zeroMatrix,hx3,hx4,hx5,sub_eq_add_neg,add_comm] using hrows 3 (Or.inr rfl) 5
  have ha:x 0=x 1:=(sub_eq_zero.mp hG).symm
  have hc:x 2=q*x 1:=(sub_eq_zero.mp hF).symm
  have hrank: (zeroMatrix p q r (x 1) (x 1) (q*x 1) 0 0 (q*0)).rank≤2:=by
    have hh:=slice_rank_le_wordSupp U V W _ h x
    rw [h2] at hh
    simpa [zeroSliceLM,ha,hc,hx3,hx4,hx5] using hh
  have hb: x 1=0:=(zeroRank_all_zero p q r (x 1) 0 hq hrank).1
  apply h0
  funext i;fin_cases i <;>simp [ha,hb,hc,hx3,hx4,hx5]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroSlice_pair_transfer
#print axioms M3Graph.R09Loc.zeroSlice_Sann_guard
