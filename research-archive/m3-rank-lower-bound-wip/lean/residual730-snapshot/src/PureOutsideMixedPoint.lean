import MixedSlotNative
import ExactPlaneEight
/-! If all but one outside literal columns are pure in the new native
pointbank, the exceptional opposite held factor is forced into the full
old rank-three pointbank. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem pure_outside_mixed_point_impossible730
    {T:Tape3 (K:=K) (I:=I)} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (a0 r0 a r:V3 (K:=K)) (ha0:a0≠0) (hr0:r0≠0) (ha:a≠0)
    (L:Finset I) (hL:activeSlice T (Matrix.vecMulVec a0 r0)=L) (h3:L.card=3)
    (l X:I) (hl:l∈L) (hX:X∉L)
    (hActive:T.gamma (Matrix.vecMulVec a r) l≠0)
    (hOutside:T.U l∉pointBank a)
    (hpure:∀i,i≠l→i≠X→T.gamma (Matrix.vecMulVec a r) i=0∨T.U i∈pointBank a):
    False:=by
  classical
  have hne:l≠X:=fun he=>hX (he ▸ hl)
  obtain ⟨j0,hq0⟩:=M3Pointcap.exists_nonzero_coord ha
  obtain ⟨j,s,hc⟩:∃j s,crossCol a j0 j s (T.U l)≠0:=by
    by_contra hn
    apply hOutside
    exact crossCol_zero_point a (T.U l) j0 hq0 (fun j s=>by by_contra hh;exact hn ⟨j,s,hh⟩)
  let f:I→K:=fun i=>T.gamma (Matrix.vecMulVec a r) i*crossCol a j0 j s (T.U i)
  have hfl:f l≠0:=mul_ne_zero hActive hc
  have hzero:∑ i,f i • T.V i=0:=native_crossCol_zero h.rotate.rotate a r j0 j s
  have hsum:∑ i∈({l,X}:Finset I),f i • T.V i=∑ i,f i • T.V i:=by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hn
    have h1:i≠l:=fun he=>hn (by simp [he])
    have h2:i≠X:=fun he=>hn (by simp [he])
    rcases hpure i h1 h2 with hz|hh
    · simp [f,hz]
    · simp [f,crossCol_point_zero a _ hh]
  rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton,hzero] at hsum
  have hv:T.V l≠0:=minimal_U_nonzero (minimal_rotate (exact_minimal21 h hI)) l
  have hfX:f X≠0:=by
    intro hz
    rw [hz,zero_smul,add_zero] at hsum
    exact (smul_ne_zero hfl hv) hsum
  have hrow:∀i∈L,(T.V i).transpose∈pointBank r0:=by
    intro i hi
    have hh:=rankOne_support3_transpose_bank h a0 r0 ha0 hr0 (by simp)
      (by rw [hL];exact h3) i (by rwa [hL])
    exact hh
  have hRel:f X • T.V X= -(f l • T.V l):=by
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hsum)
  have ht:f X • (T.V X).transpose= -(f l • (T.V l).transpose):=by
    have hh:=congrArg Matrix.transpose hRel
    simpa [Matrix.transpose_smul,Matrix.transpose_neg] using hh
  have hXV:(T.V X).transpose∈pointBank r0:=by
    apply (Submodule.smul_mem_iff _ hfX).mp
    rw [ht]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hrow l hl))
  have hcap:=exact_point_capacity3 h.reverse.rotate hI r0 hr0 (insert X L) (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hm
    · exact hXV
    · exact hrow i hm)
  rw [Finset.card_insert_of_notMem hX,h3] at hcap
  omega

#print axioms pure_outside_mixed_point_impossible730
end M3Low223
