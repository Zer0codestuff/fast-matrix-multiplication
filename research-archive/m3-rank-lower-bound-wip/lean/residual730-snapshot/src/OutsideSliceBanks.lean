import CommonRowReciprocal
import SplitConductorPure
import DoublePlaneCodeSetup
import AtomReciprocity
/-! Remove the old rank-three station from a different rank-one slice.
Dual physical probes show that the outside bank contains both its new
native pointbank and all active old literal factors. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3Conductor
variable {K P Q S I : Type*} [Field K] [Infinite K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem outside_new_pointbank {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (a0 a1:P→K) (r0 r1:S→K) (ha0:a0≠0) (hr0:r0≠0)
    (hq:Fintype.card Q=3)
    (h3:(activeSlice T (Matrix.vecMulVec a0 r0)).card=3)
    (hr:r1∉K∙r0) :
    pointBank (Q:=Q) a1 ≤ activeU T
       (activeSlice T (Matrix.vecMulVec a1 r1)\activeSlice T (Matrix.vecMulVec a0 r0)) := by
  classical
  let G0:=activeSlice T (Matrix.vecMulVec a0 r0)
  let G1:=activeSlice T (Matrix.vecMulVec a1 r1)
  let O:=G1\G0
  obtain ⟨u,hu0,hu1⟩:=line_separating_dot r1 r0 hr
  obtain ⟨b,d,hbd,_⟩:=rankOne_support3_reciprocal h a0 r0 ha0 hr0 hq h3
  intro M hM
  obtain ⟨v,rfl⟩:=pointBank_outer_exists a1 M hM
  let B:=Matrix.vecMulVec u ((dotProduct r1 u)⁻¹ • v)
  have he:Matrix.vecMulVec a1 r1*B=Matrix.vecMulVec a1 v:=by
    rw [Matrix.vecMulVec_mul_vecMulVec]
    have hn:dotProduct r1 u≠0:=by rwa [dotProduct_comm]
    simp [B,smul_smul,hn]
  have hkill (i:I) (hi:i∈G0):T.beta B i=0:=by
    have hh: T.V i=Matrix.vecMulVec (d ⟨i,hi⟩) r0:=(hbd ⟨i,hi⟩).2
    change T.beta (Matrix.vecMulVec u ((dotProduct r1 u)⁻¹ • v)) i=0
    rw [beta_outer_eval,hh,Matrix.vecMulVec_mulVec,dotProduct_comm r0 u,hu0,op_smul_eq_smul,zero_smul,zero_dotProduct]
  change Matrix.vecMulVec a1 v∈activeU T O
  rw [←he,←h.mul_cycleCB]
  apply Submodule.sum_mem
  intro i hi
  by_cases hio:i∈O
  · exact Submodule.smul_mem _ _ (activeU_mem T O i hio)
  · by_cases hi0:i∈G0
    · simp [hkill i hi0]
    · have hi1:i∉G1:=by intro hh; exact hio (Finset.mem_sdiff.mpr ⟨hh,hi0⟩)
      have hz:T.gamma (Matrix.vecMulVec a1 r1) i=0:=by simpa [G1,activeSlice] using hi1
      simp [hz]

theorem outside_old_active_mem {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (a0 a1:P→K) (r0 r1:S→K) (ha0:a0≠0) (hr0:r0≠0)
    (hq:Fintype.card Q=3)
    (h3:(activeSlice T (Matrix.vecMulVec a0 r0)).card=3)
    (hr:r0∉K∙r1)
    (l:I) (hl0:l∈activeSlice T (Matrix.vecMulVec a0 r0))
    (hl1:l∈activeSlice T (Matrix.vecMulVec a1 r1)) :
    T.U l∈activeU T
      (activeSlice T (Matrix.vecMulVec a1 r1)\activeSlice T (Matrix.vecMulVec a0 r0)) := by
  classical
  let C0:=Matrix.vecMulVec a0 r0
  let C1:=Matrix.vecMulVec a1 r1
  let G0:=activeSlice T C0
  let G1:=activeSlice T C1
  let O:=G1\G0
  let j:{i // i∈G0}:=⟨l,hl0⟩
  obtain ⟨u,hu1,hu0⟩:=line_separating_dot r0 r1 hr
  obtain ⟨b,d,hbd,hrec⟩:=rankOne_support3_reciprocal h a0 r0 ha0 hr0 hq h3
  let B:=Matrix.vecMulVec u (b j)
  have hB (i:I) (hi:i∈G0):
      T.beta B i=dotProduct r0 u*dotProduct (d ⟨i,hi⟩) (b j) := by
    have hh:T.V i=Matrix.vecMulVec (d ⟨i,hi⟩) r0:=(hbd ⟨i,hi⟩).2
    change T.beta (Matrix.vecMulVec u (b j)) i=_
    rw [beta_outer_eval,hh,Matrix.vecMulVec_mulVec]
    rw [op_smul_eq_smul,smul_dotProduct,smul_eq_mul]
  have hβ0 (i:I) (hi:i∈G0) (hne:i≠l):T.beta B i=0:=by
    have hn : (⟨i,hi⟩:{i // i∈G0})≠j:=fun he=>hne (congrArg Subtype.val he)
    have hγ : T.gamma C0 i≠0:=by simpa [G0,C0,activeSlice] using hi
    have hh:=hrec ⟨i,hi⟩ j
    rw [if_neg hn] at hh
    have hz:= (mul_eq_zero.mp hh).resolve_left hγ
    rw [hB i hi,hz,mul_zero]
  have hβl:T.beta B l≠0:=by
    have hh:=hrec j j
    rw [if_pos rfl] at hh
    have hd:dotProduct (d j) (b j)≠0:=by
      intro hz
      rw [hz,mul_zero] at hh
      exact zero_ne_one hh
    rw [hB l hl0,dotProduct_comm r0 u]
    exact mul_ne_zero hu0 hd
  have hγl:T.gamma C1 l≠0:=by simpa [G1,C1,activeSlice] using hl1
  let F:I→Matrix P Q K:=fun i=>(T.beta B i*T.gamma C1 i) • T.U i
  have hsum:∑ i,F i=0:=by
    change (∑ i,(T.beta B i*T.gamma C1 i) • T.U i)=0
    rw [h.mul_cycleCB]
    change Matrix.vecMulVec a1 r1 * Matrix.vecMulVec u (b j)=0
    rw [Matrix.vecMulVec_mul_vecMulVec,dotProduct_comm r1 u,hu1,zero_smul]
    simp
  have hnot:l∉O:=fun hi=>(Finset.mem_sdiff.mp hi).2 hl0
  have htrim:∑ i∈insert l O,F i=∑ i,F i:=by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hout
    have hne:i≠l:=fun hh=>hout (by simp [hh])
    have hn:i∉O:=fun hh=>hout (by simp [hh])
    by_cases hi0:i∈G0
    · simp [F,hβ0 i hi0 hne]
    · have hi1:i∉G1:=fun hh=>hn (Finset.mem_sdiff.mpr ⟨hh,hi0⟩)
      have hz:T.gamma C1 i=0:=by simpa [G1,activeSlice] using hi1
      simp [F,hz]
  rw [Finset.sum_insert hnot,hsum] at htrim
  have hF:F l= -(∑ i∈O,F i):=eq_neg_of_add_eq_zero_left htrim
  have hmem:F l∈activeU T O:=by
    rw [hF]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (activeU_mem T O i hi)
  exact (Submodule.smul_mem_iff _ (mul_ne_zero hβl hγl)).mp hmem

#print axioms outside_new_pointbank
#print axioms outside_old_active_mem
end M3Low223
