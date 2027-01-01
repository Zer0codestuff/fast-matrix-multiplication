import E630Proof09A


/- Exact body of ACSelectors630.lean; imports hoisted. -/
/-! Five elementary native AC test contractions for the omitted rank-one
selector. SOURCE DRAFT. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

def acTest630 (j:Fin 5):M3Low223.Mat3 (K:=K):=
  ![Matrix.vecMulVec ![1,-1,1] vec2,Matrix.vecMulVec vec2 vec2,
    Matrix.vecMulVec vec0 vec2,Matrix.vecMulVec vec1 vec0,Matrix.vecMulVec vec2 vec1] j

def acGammaKnown630 (p:Params630 K) (j:Fin 5) (i:Fin 21):K:=
  match j.val,i.val with
  | 1,5=> -p.z1
  | 1,6=>1
  | 2,7=>1
  | 3,2=> -p.z3
  | 3,5=>1
  | 3,7=> -1
  | 3,8=>1
  | 4,9=>1
  | _,_=>0

theorem ac_gamma_known630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (j:Fin 5)
    (i:Fin 21) (hi:i∈terminalKnown630):
    T.gamma (acTest630 j) i=acGammaKnown630 C.p j i:=by
  have hh:i=2∨i=5∨i=6∨i=7∨i=8∨i=9:=by simpa [terminalKnown630] using hi
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [MatrixTape.gamma]
  all_goals rw [C.W _ (by decide)]
  all_goals fin_cases j <;>simp [acTest630,acGammaKnown630,Wtable630,Matrix.vecMulVec_apply,
    Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,vec0,vec1,vec2,p0_630,p1_630] <;>ring

def selA630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C):M3Low223.Mat3 (K:=K):=
  Matrix.vecMulVec S.theta vec2

def acCoeff630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C)
    (j:Fin 5) (i:Fin 21):K:=T.gamma (acTest630 j) i*T.alpha (selA630 S) i

theorem ac_restrict630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C)
    (j:Fin 5) (G:Finset (Fin 21)) (hzero:∀i∉G,acCoeff630 S j i=0):
    ∑i∈G,acCoeff630 S j i•T.V i=selA630 S*acTest630 j:=by
  rw [←C.exact.mul_cycleAC]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i hi hn
  change acCoeff630 S j i•T.V i=0
  rw [hzero i hn,zero_smul]

theorem ac_native_point630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C) (j:Fin 5):
    selA630 S*acTest630 j∈pointBank S.theta:=by
  fin_cases j <;> change Matrix.vecMulVec S.theta vec2 * Matrix.vecMulVec _ _∈pointBank S.theta <;>
    rw [Matrix.vecMulVec_mul_vecMulVec] <;> exact pointBank_outer730 _ _

theorem omitted_ne_assigned630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C)
    (i:Fin 21) (hi:i∈assigned627):S.h≠i:=by
  intro he;exact (Finset.mem_sdiff.mp S.hUnknown).2 (he.symm▸hi)

theorem ac_first630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C):
    T.V S.h∈pointBank S.theta:=by
  have hzero(i:Fin 21) (hi:i∉({S.h}:Finset (Fin 21))):acCoeff630 S 0 i=0:=by
    by_cases hk:i∈terminalKnown630
    · simp [acCoeff630,ac_gamma_known630 C 0 i hk,acGammaKnown630]
    · have hnot:i∉insert S.h terminalKnown630:=by simp at hi ⊢;exact ⟨hi,hk⟩
      simp [acCoeff630,selA630,S.hzero i hnot]
  have he:=ac_restrict630 S 0 {S.h} hzero
  simp only [Finset.sum_singleton] at he
  have hn:selA630 S*acTest630 0=Matrix.vecMulVec S.theta vec2:=by
    change Matrix.vecMulVec S.theta vec2 * Matrix.vecMulVec (![1,-1,1]:Vec3 K) vec2=Matrix.vecMulVec S.theta vec2
    rw [Matrix.vecMulVec_mul_vecMulVec]
    simp [dotProduct,Fin.sum_univ_three,vec2]
  rw [hn] at he
  have hc:acCoeff630 S 0 S.h≠0:=by
    intro hz;apply S.thetaNZ
    funext j
    have hh:=congrFun (congrFun he j) 2
    simpa [hz,Matrix.vecMulVec_apply,Matrix.smul_apply,vec2] using hh.symm
  apply (Submodule.smul_mem_iff _ hc).mp
  rw [he];exact pointBank_outer730 _ _

theorem selector_nonold630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C):
    K∙S.theta≠K∙(vec0:Vec3 K)∧K∙S.theta≠K∙(vec1:Vec3 K):=by
  have hV:=ac_first630 S
  constructor
  · intro hn
    rw [pointBank_line_eq627 _ _ hn] at hV
    have hA:activeSlice T.rotate (Matrix.vecMulVec vec0 p0_630)=A0set630:=C.stations.A0
    have hbank:=rankOne_support3_bank C.exact.rotate vec0 p0_630 frame_vec0_ne730 p0_ne630
      (by simp) (by rw [hA];decide)
    rw [hA] at hbank
    exact filled_point_extra630 C.exact.rotate vec0 frame_vec0_ne730 A0set630 (by decide)
      (fun i hi=>by rw [←hbank];exact activeU_mem T.rotate _ _ hi)
      S.h (fun hm=>(Finset.mem_sdiff.mp S.hUnknown).2 ((show A0set630⊆assigned627 by decide) hm)) hV
  · intro hn
    rw [pointBank_line_eq627 _ _ hn] at hV
    have hA:activeSlice T.rotate (Matrix.vecMulVec vec1 p1_630)=A1set630:=C.stations.A1
    have hbank:=rankOne_support3_bank C.exact.rotate vec1 p1_630 frame_vec1_ne730 p1_ne730
      (by simp) (by rw [hA];decide)
    rw [hA] at hbank
    exact filled_point_extra630 C.exact.rotate vec1 frame_vec1_ne730 A1set630 (by decide)
      (fun i hi=>by rw [←hbank];exact activeU_mem T.rotate _ _ hi)
      S.h (fun hm=>(Finset.mem_sdiff.mp S.hUnknown).2 ((show A1set630⊆assigned627 by decide) hm)) hV

theorem ac_known_zero_outside630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C)
    (j:Fin 5) (G:Finset (Fin 21)) (hh:S.h∈G)
    (hknown:∀i∈terminalKnown630,i∉G→acGammaKnown630 C.p j i=0∨T.alpha (selA630 S) i=0):
    ∀i∉G,acCoeff630 S j i=0:=by
  intro i hi
  by_cases hk:i∈terminalKnown630
  · rcases hknown i hk hi with hγ|hα
    · simp [acCoeff630,ac_gamma_known630 C j i hk,hγ]
    · simp [acCoeff630,hα]
  · have hn:i≠S.h:=fun he=>hi (he.symm▸hh)
    have hnot:i∉insert S.h terminalKnown630:=by simp [hn,hk]
    rw [acCoeff630,show T.alpha (selA630 S) i=0 from S.hzero i hnot,mul_zero]

#print axioms ac_gamma_known630
#print axioms ac_first630
#print axioms selector_nonold630
end M3Low630
