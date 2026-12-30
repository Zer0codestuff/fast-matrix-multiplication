import ChartOnePUZeroEndpoint730
import ChartZeroPVProjection730
/-! Mixed projected relations force a=0,d=1 in chart1 z=0. The earlier
zero-correction case is excluded directly by the exact independent
quartet lemma. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem chartOne_PU_zero_projection730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T) (hz:C.z=0)
    (k:Fin 21) (hk:k∉({1,3,6,8,9,10,11}:Finset (Fin 21)))
    (p:Fin 3→K) (A:Fin 21→K)
    (hA:∀i,A i=T.reverse.alpha (Matrix.vecMulVec ![0,C.d,1] p) i)
    (h3:A 3≠0)
    (hOld:∀i∈({1,8}:Finset (Fin 21)),∀j s,A i*crossCol ![0,C.d,1] 2 j s (T.V i).transpose=0)
    (hRel:∀i∈({9,10,11,k}:Finset (Fin 21)),∃w:K,∀j s,
      A i*crossCol ![0,C.d,1] 2 j s (T.V i).transpose=
      w*(A 3*crossCol ![0,C.d,1] 2 j s (T.V 3).transpose))
    (hSupp:∀i∉({1,3,6,8,9,10,11,k}:Finset (Fin 21)),A i=0):
    C.a=0∧C.d=1∧A 1=0∧A 9=0∧A 10=0∧A 11≠0:=by
  classical
  let S:=T.reverse
  let q:Fin 3→K:=![0,C.d,1]
  have hV3:(T.V 3).transpose=Matrix.vecMulVec vecJ ![-C.a,C.a,1+C.a]:=by rw [C.V3,Matrix.transpose_vecMulVec]
  have hV9:(T.V 9).transpose=Matrix.vecMulVec vecJ ![1,-1,-1]:=by rw [C.V9,Matrix.transpose_vecMulVec]
  have hV10:(T.V 10).transpose=Matrix.vecMulVec vec1 ![-1,C.b,1]:=by rw [C.V10,Matrix.transpose_vecMulVec]
  have hV11:(T.V 11).transpose=Matrix.vecMulVec vec0 vec2:=by rw [C.V11,Matrix.transpose_vecMulVec]
  have hV1:(T.V 1).transpose=Matrix.vecMulVec vec1 vec0:=by rw [C.V1,Matrix.transpose_vecMulVec]
  have h9:A 9=0:=by
    obtain ⟨w,hw⟩:=hRel 9 (by simp)
    have h0:=hw 0 0
    have h2:=hw 0 2
    rw [hV9,hV3,crossCol_outer730,crossCol_outer730] at h0 h2
    simp [vecJ] at h0 h2
    have hW:w*A 3=0:=by linear_combination -h0-h2
    have hw0:w=0:=(mul_eq_zero.mp hW).resolve_right h3
    simpa [hw0] using h0
  have h10:A 10=0:=by
    obtain ⟨w,hw⟩:=hRel 10 (by simp)
    have h0:=hw 0 2
    have h2:=hw 1 2
    have h1:=hw 0 0
    rw [hV10,hV3,crossCol_outer730,crossCol_outer730] at h0 h1
    simp [vec1,vecJ] at h0 h1
    have hW:w*A 3=0:=by
      rcases h0 with h|h|h
      · rw [h,zero_mul]
      · rw [h,mul_zero]
      · rcases h1 with h'|h'|h'
        · rw [h',zero_mul]
        · rw [h',mul_zero]
        · exact False.elim ((one_ne_zero (α:=K)) (by simpa [h'] using h))
    have hw0:w=0:=(mul_eq_zero.mp hW).resolve_right h3
    rw [hV10,crossCol_outer730,hw0,zero_mul] at h2
    simpa [vec1] using h2
  have h1:A 1=0:=by
    have hh:=hOld 1 (by simp) 1 0
    rw [hV1,crossCol_outer730] at hh
    simpa [vec1,vec0] using hh
  have h11:A 11≠0:=by
    intro hn
    let f0:Fin 21→K:=fun j=>A j*crossCol q 2 0 0 (T.V j).transpose
    let f2:Fin 21→K:=fun j=>A j*crossCol q 2 0 2 (T.V j).transpose
    let f:=fun j=>f0 j+f2 j
    have hf3:f 3≠0:=by
      have hh:f 3=A 3:=by
        change A 3*crossCol q 2 0 0 (T.V 3).transpose+A 3*crossCol q 2 0 2 (T.V 3).transpose=A 3
        rw [hV3,crossCol_outer730,crossCol_outer730]
        simp [q,vecJ]
        ring
      rwa [hh]
    have hzero:∑ i,f i•S.W i=0:=by
      have hh0:=native_crossCol_zero h.reverse q p 2 0 0
      have hh2:=native_crossCol_zero h.reverse q p 2 0 2
      have e0:∑ i,f0 i•S.W i=0:=by simpa only [f0,hA,S,MatrixTape.reverse] using hh0
      have e2:∑ i,f2 i•S.W i=0:=by simpa only [f2,hA,S,MatrixTape.reverse] using hh2
      simp only [f,add_smul,Finset.sum_add_distrib,e0,e2,add_zero]
    have hs:∀i,i≠3→i≠k→f i=0:=by
      intro i hi hk'
      by_cases hm:i∈({1,3,6,8,9,10,11,k}:Finset (Fin 21))
      · have hh:i=1∨i=6∨i=8∨i=9∨i=10∨i=11:=by simp at hm;aesop
        rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
        · simp [f,f0,f2,h1]
        · change A 6*crossCol q 2 0 0 (T.V 6).transpose+A 6*crossCol q 2 0 2 (T.V 6).transpose=0
          rw [C.V6,Matrix.transpose_vecMulVec,crossCol_outer730,crossCol_outer730]
          simp [q,vec1]
        · change A 8*crossCol q 2 0 0 (T.V 8).transpose+A 8*crossCol q 2 0 2 (T.V 8).transpose=0
          rw [hOld 8 (by simp) 0 0,hOld 8 (by simp) 0 2,zero_add]
        · simp [f,f0,f2,h9]
        · simp [f,f0,f2,h10]
        · simp [f,f0,f2,hn]
      · simp [f,f0,f2,hSupp i hm]
    apply projected_pair_forbidden730 h.reverse ![1,0,1] vec1 v101_ne730 vec1_ne730 B1set
      ((reverse_beta730 T vec1 ![1,0,1]).trans C.stations.B1) (by decide)
      3 k (by decide) _ f hf3 hs hzero
    intro hm;apply hk;simp [B1set] at hm
    rcases hm with rfl|rfl|rfl <;> decide
  obtain ⟨w,hw⟩:=hRel 11 (by simp)
  have e2:=hw 0 2
  have e0:=hw 0 0
  have e1:=hw 1 2
  rw [hV11,hV3,crossCol_outer730,crossCol_outer730] at e2 e0 e1
  simp [vec0,vec2,vecJ] at e2 e0 e1
  have hwn:w≠0:=by
    intro hn;apply h11
    simpa [hn] using e2
  have ha:C.a=0:=by
    rcases e0.symm with hh|hh
    · exact hh.resolve_left h3
    · exact False.elim (hwn hh)
  have hd:C.d=1:=by
    rcases e1.symm with hh|hh
    · rcases hh.resolve_left h3 with hd|hbad
      · exact (sub_eq_zero.mp hd).symm
      · exact False.elim ((one_ne_zero (α:=K)) (by simpa [ha] using hbad))
    · exact False.elim (hwn hh)
  exact ⟨ha,hd,h1,h9,h10,h11⟩

#print axioms chartOne_PU_zero_projection730
end M3Low223
