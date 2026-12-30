import ChartSelectorKnown730
import SelectorThreeOutside730
/-! An arbitrary third outside label in exact-six chart1 planes.
The assigned solo of the opposite station is allowed. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem chartOne_PU_exact6_extra_no_selector730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (k:Fin 21) (hk:k∉pu5set730)
    (hplane:plane730 T.reverse vec1=insert k pu5set730)
    (q0 p0:(Fin 3→K)) (hq0:q0≠0) (hp0:p0≠0)
    (hα:(T.reverse).alpha (Matrix.vecMulVec q0 p0) 6=1)
    (hs:∀i∉insert k pu5set730,i≠6→(T.reverse).alpha (Matrix.vecMulVec q0 p0) i=0):False:=by
  classical
  let S: Tape730 (K:=K):=T.reverse
  let q:(Fin 3→K):=![0,C.d,1]
  let r:(Fin 3→K):=vec1
  let t:(Fin 3→K):=![1,0,1]
  have hq:q≠0:=by intro he;have hh:=congrFun he 2;simpa [q] using hh
  have hA:activeSlice S (Matrix.vecMulVec ![1,1,0] r)=A1set:=(reverse_alpha730 T vec1 ![1,1,0]).trans C.stations.A1
  have hB:activeSlice S.rotate.rotate (Matrix.vecMulVec t vec1)=B1set:=(reverse_beta730 T vec1 ![1,0,1]).trans C.stations.B1
  have hV:S.V 6=Matrix.vecMulVec q r:=by change (T.V 6).transpose= _;rw [C.V6,Matrix.transpose_vecMulVec]
  obtain ⟨p,hp,hx,hzero⟩:=normalize_exterior_selector730 h.reverse ![1,1,0] r q
    v110_ne730 vec1_ne730 hq (insert k pu5set730)
    (by intro i hi;rw [←hplane,mem_plane730] at hi;exact hi)
    6 (by rw [hA];decide) hV q0 p0 hq0 hp0 hα hs
  have hX:S.V 6∈pointBank q:=by rw [hV];exact pointBank_outer730 _ _
  have hsub:B1set⊆pu5set730:=by decide
  have h9:9≠k:=fun he=>hk (he ▸ (by decide:9∈pu5set730))
  have h10:10≠k:=fun he=>hk (he ▸ (by decide:10∈pu5set730))
  have hnot:k∉B1set:=fun hm=>hk (hsub hm)
  have hset:B1set∪({9,10,k}:Finset (Fin 21))=insert k pu5set730:=by
    ext i
    have hh:B1set∪({9,10}:Finset (Fin 21))=pu5set730:=by decide
    rw [←hh]
    simp
    tauto
  have hd:Disjoint B1set ({9,10,k}:Finset (Fin 21)):=by
    rw [Finset.disjoint_left]
    intro i hi ho
    simp at ho
    rcases ho with rfl|rfl|rfl
    · exact (by decide:9∉B1set) hi
    · exact (by decide:10∉B1set) hi
    · exact hnot hi
  have hsup:∀i∉insert 6 (B1set∪({9,10,k}:Finset (Fin 21))),S.alpha (Matrix.vecMulVec q p) i=0:=by
    rw [hset]
    intro i hi
    apply hzero i
    · intro hm;exact hi (Finset.mem_insert_of_mem hm)
    · intro he;exact hi (he.symm▸Finset.mem_insert_self _ _)
  have hno:= PU_selector_not_atom730 C.stations q p hq hp hx
  obtain ⟨hVLI,hWLI,hNot1,hNot2⟩:=chartOne_PU_projected_geometry730 C
  exact projected_three_outside_exclusion730 h.reverse q p t vec1 2 0 B1set
    9 10 k 6 1 3 (by decide) h9 h10 (by decide) (by decide) (by decide) hd
    (by simp [q]) hq hp hX hsup v101_ne730 vec1_ne730 (by simp [t,vec1]) hB (by decide) hVLI hWLI hNot1 hNot2 hno

#print axioms chartOne_PU_exact6_extra_no_selector730

theorem chartOne_PV_exact6_extra_no_selector730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (k:Fin 21) (hk:k∉pv5set730)
    (hplane:plane730 T.rotate.rotate ![1,0,1]=insert k pv5set730)
    (q0 p0:(Fin 3→K)) (hq0:q0≠0) (hp0:p0≠0)
    (hα:(T.rotate.rotate).alpha (Matrix.vecMulVec q0 p0) 8=1)
    (hs:∀i∉insert k pv5set730,i≠8→(T.rotate.rotate).alpha (Matrix.vecMulVec q0 p0) i=0):False:=by
  classical
  let S: Tape730 (K:=K):=T.rotate.rotate
  let q:(Fin 3→K):=![C.c,-1,1]
  let r:(Fin 3→K):=![1,0,1]
  let t:(Fin 3→K):=vec1
  have hq:q≠0:=by intro he;have hh:=congrFun he 2;simpa [q] using hh
  have hA:activeSlice S (Matrix.vecMulVec vec1 r)=B1set:=C.stations.B1
  have hB:activeSlice S.rotate.rotate (Matrix.vecMulVec t ![1,1,0])=A1set:=C.stations.A1
  have hV:S.V 8=Matrix.vecMulVec q r:=C.U8
  obtain ⟨p,hp,hx,hzero⟩:=normalize_exterior_selector730 h.rotate.rotate vec1 r q
    vec1_ne730 v101_ne730 hq (insert k pv5set730)
    (by intro i hi;rw [←hplane,mem_plane730] at hi;exact hi)
    8 (by rw [hA];decide) hV q0 p0 hq0 hp0 hα hs
  have hX:S.V 8∈pointBank q:=by rw [hV];exact pointBank_outer730 _ _
  have hsub:A1set⊆pv5set730:=by decide
  have h9:9≠k:=fun he=>hk (he ▸ (by decide:9∈pv5set730))
  have h10:10≠k:=fun he=>hk (he ▸ (by decide:10∈pv5set730))
  have hnot:k∉A1set:=fun hm=>hk (hsub hm)
  have hset:A1set∪({9,10,k}:Finset (Fin 21))=insert k pv5set730:=by
    ext i
    have hh:A1set∪({9,10}:Finset (Fin 21))=pv5set730:=by decide
    rw [←hh]
    simp
    tauto
  have hd:Disjoint A1set ({9,10,k}:Finset (Fin 21)):=by
    rw [Finset.disjoint_left]
    intro i hi ho
    simp at ho
    rcases ho with rfl|rfl|rfl
    · exact (by decide:9∉A1set) hi
    · exact (by decide:10∉A1set) hi
    · exact hnot hi
  have hsup:∀i∉insert 8 (A1set∪({9,10,k}:Finset (Fin 21))),S.alpha (Matrix.vecMulVec q p) i=0:=by
    rw [hset]
    intro i hi
    apply hzero i
    · intro hm;exact hi (Finset.mem_insert_of_mem hm)
    · intro he;exact hi (he.symm▸Finset.mem_insert_self _ _)
  have hno:= PV_selector_not_atom730 C.stations q p hq hp hx
  obtain ⟨hVLI,hWLI,hNot1,hNot2⟩:=chartOne_PV_projected_geometry730 C
  exact projected_three_outside_exclusion730 h.rotate.rotate q p t ![1,1,0] 2 1 A1set
    9 10 k 8 2 4 (by decide) h9 h10 (by decide) (by decide) (by decide) hd
    (by simp [q]) hq hp hX hsup vec1_ne730 v110_ne730 (by simp [t,vec1]) hB (by decide) hVLI hWLI hNot1 hNot2 hno

#print axioms chartOne_PV_exact6_extra_no_selector730

end M3Low223
