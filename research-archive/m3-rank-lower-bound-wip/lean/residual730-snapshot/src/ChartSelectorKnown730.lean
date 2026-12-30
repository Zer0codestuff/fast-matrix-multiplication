import KnownExtraGeometry730
import ChartSelectorNoAtom730
/-! Exact-five/two known and exact-six/three known exterior
selector impossibility in the explicit 730 charts. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem chartZero_PV_exact6_no_selector730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730ZeroGeneral T) 
    (hplane:plane730 T.rotate.rotate vec0=pv6set730)
    (q0 p0:(Fin 3→K)) (hq0:q0≠0) (hp0:p0≠0)
    (hα:(T.rotate.rotate).alpha (Matrix.vecMulVec q0 p0) 8=1)
    (hs:∀i∉pv6set730,i≠8→(T.rotate.rotate).alpha (Matrix.vecMulVec q0 p0) i=0):False:=by
  classical
  let S: Tape730 (K:=K):=T.rotate.rotate
  let q:(Fin 3→K):=![C.c,-1,1]
  let r:(Fin 3→K):=vec0
  let t:(Fin 3→K):=vec1
  have hq:q≠0:=by intro he;have hh:=congrFun he 2;simpa [q] using hh
  have hA:activeSlice S (Matrix.vecMulVec vec1 r)=B1set:=C.stations.B1
  have hB:activeSlice S.rotate.rotate (Matrix.vecMulVec t ![1,1,0])=A1set:=C.stations.A1
  have hV:S.V 8=Matrix.vecMulVec q r:=C.U8
  obtain ⟨p,hp,hx,hzero⟩:=normalize_exterior_selector730 h.rotate.rotate vec1 r q
    vec1_ne730 vec0_ne730 hq pv6set730
    (by intro i hi;rw [←hplane,mem_plane730] at hi;exact hi)
    8 (by rw [hA];decide) hV q0 p0 hq0 hp0 hα hs
  have hX:S.V 8∈pointBank q:=by rw [hV];exact pointBank_outer730 _ _
  have hsup:∀i∉insert 8 (A1set∪({9,10,11}:Finset (Fin 21))),S.alpha (Matrix.vecMulVec q p) i=0:=by
    intro i hi
    apply hzero i
    · have hset:A1set∪({9,10,11}:Finset (Fin 21))=pv6set730:=by decide
      intro hm;exact hi (Finset.mem_insert_of_mem (hset.symm▸hm))
    · intro he;exact hi (he.symm▸Finset.mem_insert_self _ _)
  have hno:= PV_selector_not_atom730 C.stations q p hq hp hx
  have hWLI:LinearIndependent K (fun i:{j // j∈({9,10,11}:Finset (Fin 21))}=>colProj730 t 1 (S.W i.val)):=
    chartZero_PV_three_projected730 C
  exact projected_known_outside_exclusion730 h.rotate.rotate q p t ![1,1,0] 2 1 A1set {9,10,11} 8
    (by decide) (by simp [q]) hq hp hX hsup vec1_ne730 v110_ne730 (by simp [t,vec1]) hB (by decide) hWLI hno

#print axioms chartZero_PV_exact6_no_selector730

theorem chartOne_PU_exact6_no_selector730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T) (hz:C.z=0)
    (hplane:plane730 T.reverse vec1=pu6set730)
    (q0 p0:(Fin 3→K)) (hq0:q0≠0) (hp0:p0≠0)
    (hα:(T.reverse).alpha (Matrix.vecMulVec q0 p0) 6=1)
    (hs:∀i∉pu6set730,i≠6→(T.reverse).alpha (Matrix.vecMulVec q0 p0) i=0):False:=by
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
    v110_ne730 vec1_ne730 hq pu6set730
    (by intro i hi;rw [←hplane,mem_plane730] at hi;exact hi)
    6 (by rw [hA];decide) hV q0 p0 hq0 hp0 hα hs
  have hX:S.V 6∈pointBank q:=by rw [hV];exact pointBank_outer730 _ _
  have hsup:∀i∉insert 6 (B1set∪({9,10,11}:Finset (Fin 21))),S.alpha (Matrix.vecMulVec q p) i=0:=by
    intro i hi
    apply hzero i
    · have hset:B1set∪({9,10,11}:Finset (Fin 21))=pu6set730:=by decide
      intro hm;exact hi (Finset.mem_insert_of_mem (hset.symm▸hm))
    · intro he;exact hi (he.symm▸Finset.mem_insert_self _ _)
  have hno:= PU_selector_not_atom730 C.stations q p hq hp hx
  have hWLI:LinearIndependent K (fun i:{j // j∈({9,10,11}:Finset (Fin 21))}=>colProj730 t 0 (S.W i.val)):=
    chartOne_PU_three_projected730 C hz
  exact projected_known_outside_exclusion730 h.reverse q p t vec1 2 0 B1set {9,10,11} 6
    (by decide) (by simp [q]) hq hp hX hsup v101_ne730 vec1_ne730 (by simp [t,vec1]) hB (by decide) hWLI hno

#print axioms chartOne_PU_exact6_no_selector730

theorem chartOne_PU_exact5_no_selector730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T) 
    (hplane:plane730 T.reverse vec1=pu5set730)
    (q0 p0:(Fin 3→K)) (hq0:q0≠0) (hp0:p0≠0)
    (hα:(T.reverse).alpha (Matrix.vecMulVec q0 p0) 6=1)
    (hs:∀i∉pu5set730,i≠6→(T.reverse).alpha (Matrix.vecMulVec q0 p0) i=0):False:=by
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
    v110_ne730 vec1_ne730 hq pu5set730
    (by intro i hi;rw [←hplane,mem_plane730] at hi;exact hi)
    6 (by rw [hA];decide) hV q0 p0 hq0 hp0 hα hs
  have hX:S.V 6∈pointBank q:=by rw [hV];exact pointBank_outer730 _ _
  have hsup:∀i∉insert 6 (B1set∪({9,10}:Finset (Fin 21))),S.alpha (Matrix.vecMulVec q p) i=0:=by
    intro i hi
    apply hzero i
    · have hset:B1set∪({9,10}:Finset (Fin 21))=pu5set730:=by decide
      intro hm;exact hi (Finset.mem_insert_of_mem (hset.symm▸hm))
    · intro he;exact hi (he.symm▸Finset.mem_insert_self _ _)
  have hno:= PU_selector_not_atom730 C.stations q p hq hp hx
  have hWLI:LinearIndependent K (fun i:{j // j∈({9,10}:Finset (Fin 21))}=>colProj730 t 0 (S.W i.val)):=
    projected_two_transfer730 (fun i=>colProj730 (![1,0,1]:(Fin 3→K)) 0 (S.W i)) (chartOne_PU_projected_geometry730 C).2.1
  exact projected_known_outside_exclusion730 h.reverse q p t vec1 2 0 B1set {9,10} 6
    (by decide) (by simp [q]) hq hp hX hsup v101_ne730 vec1_ne730 (by simp [t,vec1]) hB (by decide) hWLI hno

#print axioms chartOne_PU_exact5_no_selector730

theorem chartOne_PV_exact5_no_selector730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T) 
    (hplane:plane730 T.rotate.rotate ![1,0,1]=pv5set730)
    (q0 p0:(Fin 3→K)) (hq0:q0≠0) (hp0:p0≠0)
    (hα:(T.rotate.rotate).alpha (Matrix.vecMulVec q0 p0) 8=1)
    (hs:∀i∉pv5set730,i≠8→(T.rotate.rotate).alpha (Matrix.vecMulVec q0 p0) i=0):False:=by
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
    vec1_ne730 v101_ne730 hq pv5set730
    (by intro i hi;rw [←hplane,mem_plane730] at hi;exact hi)
    8 (by rw [hA];decide) hV q0 p0 hq0 hp0 hα hs
  have hX:S.V 8∈pointBank q:=by rw [hV];exact pointBank_outer730 _ _
  have hsup:∀i∉insert 8 (A1set∪({9,10}:Finset (Fin 21))),S.alpha (Matrix.vecMulVec q p) i=0:=by
    intro i hi
    apply hzero i
    · have hset:A1set∪({9,10}:Finset (Fin 21))=pv5set730:=by decide
      intro hm;exact hi (Finset.mem_insert_of_mem (hset.symm▸hm))
    · intro he;exact hi (he.symm▸Finset.mem_insert_self _ _)
  have hno:= PV_selector_not_atom730 C.stations q p hq hp hx
  have hWLI:LinearIndependent K (fun i:{j // j∈({9,10}:Finset (Fin 21))}=>colProj730 t 1 (S.W i.val)):=
    projected_two_transfer730 (fun i=>colProj730 (vec1:(Fin 3→K)) 1 (S.W i)) (chartOne_PV_projected_geometry730 C).2.1
  exact projected_known_outside_exclusion730 h.rotate.rotate q p t ![1,1,0] 2 1 A1set {9,10} 8
    (by decide) (by simp [q]) hq hp hX hsup vec1_ne730 v110_ne730 (by simp [t,vec1]) hB (by decide) hWLI hno

#print axioms chartOne_PV_exact5_no_selector730

end M3Low223
