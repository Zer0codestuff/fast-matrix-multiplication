import BMixedSliceMapsPack
import BMixedBLinePack
import BMixedCLinePack


/- SOURCE R09MixedTransfer.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem mixedSliceB_noRankOne (p q:K) (hp:p≠0) (hq:q≠0) (hp1:p≠1) (hq1:q≠1) (x:Test6 K)
    (h:(mixedSliceB p q x).rank≤1):x=0:=by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=mixedB_no_rank_one p q _ _ _ _ _ _ hp hq hp1 hq1 h
  funext i;fin_cases i <;>simp [h0,h1,h2,h3,h4,h5]

theorem mixedSliceC_noRankOne (p r:K) (hp:p≠0) (hr:r≠0) (hp1:p≠1) (hr1:r≠1) (x:Test6 K)
    (h:(mixedSliceC p r x).rank≤1):x=0:=by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=mixedC_no_rank_one p r _ _ _ _ _ _ hp hr hp1 hr1 h
  funext i;fin_cases i <;>simp [h0,h1,h2,h3,h4,h5]

theorem mixedSliceA_noRankOne_S (q r:K) (hq:q≠0) (hr:r≠0) (hr1:r≠1) (x:Test6 K) (hx:x∈testS)
    (h:(mixedSliceA q r x).rank≤1):x=0:=by
  obtain ⟨hd,he,hf⟩:=(mem_testS x).mp hx
  by_cases hc:x 2=0
  · have heq:mixedSliceA q r x=zeroSliceLM 1 q r x:=by ext i j;simp [mixedSliceA,zeroSliceLM,mixedMatrixA,hc,hf]
    rw [heq] at h
    exact zeroSliceLM_no_rank_one 1 q r one_ne_zero hq hr x h
  · by_cases hb:x 1=0
    · have hh:=rank_one_minor_zero _ h 3 1 1 2
      simp [mixedSliceA,mixedMatrixA,zeroMatrix,hd,he,hf,hb, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at hh
      have heq:(1-r)*x 2*r*x 2=0:=by linear_combination hh
      exact False.elim ((mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr1.symm) hc) hr) hc) heq)
    · have hh:=rank_one_minor_zero _ h 3 2 1 2
      simp [mixedSliceA,mixedMatrixA,zeroMatrix,hd,he,hf, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at hh
      have heq:(1-r)*x 2*q*r*x 1=0:=by linear_combination hh
      exact False.elim ((mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr1.symm) hc) hq) hr) hb) heq)

theorem mixedSliceA_noRankOne_R (q r:K) (hq:q≠0) (hr:r≠0) (x:Test6 K) (hx:x∈testR)
    (h:(mixedSliceA q r x).rank≤1):x=0:=by
  obtain ⟨h1,h2,h4,h5⟩:=(mem_testR x).mp hx
  have heq:mixedSliceA q r x=zeroSliceLM 1 q r x:=by ext i j;simp [mixedSliceA,zeroSliceLM,mixedMatrixA,h2,h5]
  rw [heq] at h
  exact zeroSliceLM_no_rank_one 1 q r one_ne_zero hq hr x h

theorem SliceModel.ann_next_rows {U V W:Bank9 K} {M:Test6 K→ₗ[K]Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (x:Test6 K) (hann:∀r∈testCode V testR,testEval U x*r=0):
    ∀j:Fin 6,j=0∨j=3→∀k:Fin 6,M x j k=0:=by
  intro j hj k
  have hh:=hann (testEval V (e6 j)) ⟨e6 j,e6_mem_testR j hj,rfl⟩
  rw [h.exactSlice]
  apply Finset.sum_eq_zero
  intro i hi
  have ht:=congrFun hh i
  rw [Pi.mul_apply,eval_basis_test] at ht
  simp [ht]

theorem SliceModel.ann_prev_of_columns {U V W:Bank9 K} {M:Test6 K→ₗ[K]Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (x:Test6 K) (hr:2≤(M x).rank) (h2:(wordSupp (testEval U x)).card=2)
    (hcol:∀i:Fin 6,M x i 0=0∧M x i 3=0):∀r∈testCode W testR,testEval U x*r=0:=by
  rintro _ ⟨r,hrR,rfl⟩
  obtain ⟨h1,h2',h4,h5⟩:=(mem_testR r).mp hrR
  have hM:(M x).mulVec r=0:=by
    funext i
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,h1,h2',h4,h5,(hcol i).1,(hcol i).2]
  exact h.two_term_ann x r hr h2 hM

theorem mixedB_ann_transfer (p q:K) (hp:p≠0) (hq:q≠0) (hp1:p≠1) (hq1:q≠1)
    (U V W:Bank9 K) (h:SliceModel U V W (mixedSliceB p q)):
    ∀b∈fullCode U,b≠0→(wordSupp b).card=2→
      (∀r∈testCode V testR,b*r=0)→∀r∈testCode W testR,b*r=0:=by
  rintro _ ⟨x,rfl⟩ hx0 h2 hann
  have hlow:2≤(mixedSliceB p q x).rank:=by
    by_contra hn
    have he:=mixedSliceB_noRankOne p q hp hq hp1 hq1 x (by omega)
    exact hx0 (by rw [he,map_zero])
  have rows:=h.ann_next_rows x hann
  have hD:x 3-x 4=0:=by have hh:=rows 3 (Or.inr rfl) 3;simp [mixedSliceB,mixedMatrixB,zeroMatrix] at hh;linear_combination -hh
  have hE:q*x 4-x 5=0:=by simpa [mixedSliceB,mixedMatrixB,zeroMatrix] using rows 0 (Or.inl rfl) 3
  apply h.ann_prev_of_columns x hlow h2
  intro i;fin_cases i <;>simp [mixedSliceB,mixedMatrixB,zeroMatrix,hD,hE]

theorem mixedC_ann_transfer (p r:K) (hp:p≠0) (hr:r≠0) (hp1:p≠1) (hr1:r≠1)
    (U V W:Bank9 K) (h:SliceModel U V W (mixedSliceC p r)):
    ∀b∈fullCode U,b≠0→(wordSupp b).card=2→
      (∀z∈testCode V testR,b*z=0)→∀z∈testCode W testR,b*z=0:=by
  rintro _ ⟨x,rfl⟩ hx0 h2 hann
  have hlow:2≤(mixedSliceC p r x).rank:=by
    by_contra hn
    have he:=mixedSliceC_noRankOne p r hp hr hp1 hr1 x (by omega)
    exact hx0 (by rw [he,map_zero])
  have hup:=slice_rank_le_wordSupp U V W _ h x
  rw [h2] at hup
  have rows:=h.ann_next_rows x hann
  have hD:x 3-x 4=0:=by have hh:=rows 3 (Or.inr rfl) 3;simp [mixedSliceC,mixedMatrixC,zeroMatrix] at hh;linear_combination -hh
  have hE:x 4-x 5=0:=by simpa [mixedSliceC,mixedMatrixC,zeroMatrix] using rows 0 (Or.inl rfl) 3
  have hb:x 1=0:=by
    by_contra hb
    apply mixedC_quot_nonzero_b p r (x 0) (x 1) (x 2) (x 4) hp1 hr hb
    have hd:=sub_eq_zero.mp hD
    have hf: x 5=x 4:=(sub_eq_zero.mp hE).symm
    simpa [mixedSliceC,hd,hf] using hup
  apply h.ann_prev_of_columns x hlow h2
  intro i;fin_cases i <;>simp [mixedSliceC,mixedMatrixC,zeroMatrix,hD,hE,hb]

theorem mixedA_Sann (q r:K) (hq:q≠0) (hr1:r≠1) (U V W:Bank9 K) (h:SliceModel U V W (mixedSliceA q r)):
    ∀s∈testCode U testS,s≠0→¬∀z∈testCode V testR,s*z=0:=by
  rintro _ ⟨x,hx,rfl⟩ hx0 hann
  have rows:=h.ann_next_rows x hann
  obtain ⟨hd,he,hf⟩:=(mem_testS x).mp hx
  have hc0:(1-r)*x 2=0:=by simpa [mixedSliceA,mixedMatrixA,zeroMatrix,hd,he,hf] using rows 3 (Or.inr rfl) 1
  have hc:x 2=0:=(mul_eq_zero.mp hc0).resolve_left (sub_ne_zero.mpr hr1.symm)
  have hb0:q*x 1=0:=by simpa [mixedSliceA,mixedMatrixA,zeroMatrix,hd,he,hf,hc] using rows 0 (Or.inl rfl) 5
  have hb:x 1=0:=(mul_eq_zero.mp hb0).resolve_left hq
  have ha:x 0=0:=by simpa [mixedSliceA,mixedMatrixA,zeroMatrix,hd,he,hf,hb] using rows 3 (Or.inr rfl) 5
  have hzero:x=0:=by funext i;fin_cases i <;>simp [ha,hb,hc,hd,he,hf]
  exact hx0 (by rw [hzero,map_zero])
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedB_ann_transfer
#print axioms M3Graph.R09Loc.mixedC_ann_transfer
#print axioms M3Graph.R09Loc.mixedA_Sann
