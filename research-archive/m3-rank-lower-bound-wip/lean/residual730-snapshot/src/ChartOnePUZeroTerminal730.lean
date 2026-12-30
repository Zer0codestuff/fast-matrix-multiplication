import ChartOnePUZeroProjection730
import RankFiveSliceObstruction
import DummyAxisChoice730
/-! Final chart1 z=0 PU exact-seven contradiction. The support-five
native rank obstruction is applied in the transposed C orientation. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem chartOne_zero_rank5_terminal730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (hz:C.z=0) (ha:C.a=0) (hd:C.d=1)
    (p:Fin 3→K) (hp:p≠0)
    (G:Finset (Fin 21)) (hG:G=activeSlice T.reverse.rotate (Matrix.vecMulVec ![0,C.d,1] p))
    (h5:G.card≤5) (h3:3∈G) (h8:8∈G) (h11:11∈G):False:=by
  let S:=T.reverse.rotate
  let q:Fin 3→K:=![0,C.d,1]
  have hq:q≠0:=by intro he;have hh:=congrFun he 2;simpa [q] using hh
  have hU:S.U 3∉pointBank q:=by
    intro hm
    change (T.V 3).transpose∈pointBank q at hm
    rw [C.V3,ha,neg_zero,add_zero,Matrix.transpose_vecMulVec] at hm
    obtain ⟨x,hx⟩:=Submodule.mem_span_singleton.mp
      (pointBank_outer_col730 vecJ ![0,0,1] q
        (by intro hz;have he:=congrFun hz 2;simpa using he) hm)
    have hx0:=congrFun hx 0
    simpa [q,vecJ] using hx0
  have hst:LinearIndependent K (![vec0,![C.c,-1,1]]:Fin 2→Fin 3→K):=by
    apply Fintype.linearIndependent_iff.mpr
    intro c he j
    rw [Fin.sum_univ_two] at he
    have e1:=congrFun he 1
    have hc1:c 1=0:=by simpa [vec0] using e1
    have e0:=congrFun he 0
    have hc0:c 0=0:=by simpa [vec0,hc1] using e0
    fin_cases j <;> assumption
  have hx:(vec2:Fin 3→K)∉Submodule.span K (Set.range (![vec0,![C.c,-1,1]]:Fin 2→Fin 3→K)):=by
    intro hm
    rw [pair_range730] at hm
    obtain ⟨u,v,he⟩:=Submodule.mem_span_pair.mp hm
    have hh:=congrFun he 1
    have hv:v=0:=by simpa [vec0,vec2] using hh
    have hh':=congrFun he 2
    simpa [vec0,vec2,hv] using hh'
  have hV3:S.V 3=Matrix.vecMulVec ![1,0,1] vec0:=by change (T.U 3).transpose=_;rw [C.U3,Matrix.transpose_vecMulVec]
  have hV8:S.V 8=Matrix.vecMulVec ![1,0,1] ![C.c,-1,1]:=by change (T.U 8).transpose=_;rw [C.U8,Matrix.transpose_vecMulVec]
  have hV11:S.V 11=Matrix.vecMulVec vec2 vec2:=by
    change (T.U 11).transpose=_
    rw [C.U11,hz,neg_zero,Matrix.transpose_vecMulVec]
    rfl
  exact native_rank_five_forbidden730 h.reverse.rotate q p ![1,0,1] vec2 vec0 ![C.c,-1,1] vec2
    hq hp v101_ne730 vec2_ne730 hst hx G hG h5 3 3 8 11 h3 h3 h8 h11 hU hV3 hV8 hV11

theorem chartOne_PU_zero_exact7_terminal730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (hz:C.z=0) (k:Fin 21) (hk:k∉({1,3,6,8,9,10,11,12}:Finset (Fin 21)))
    (hplane:plane730 T.reverse vec1=insert k pu6set730):
    False:=by
  classical
  let S:=T.reverse
  let I₀:=insert k pu6set730
  let O:=I₀\B1set
  have h7:I₀.card=7:=by
    rw [Finset.card_insert_of_notMem (show k∉pu6set730 by intro hm;exact hk ((show pu6set730⊆({1,3,6,8,9,10,11,12}:Finset (Fin 21)) by decide) hm))]
    decide
  have hL:B1set⊆I₀:=by
    intro i hi
    have hh:B1set⊆pu6set730:=by decide
    exact Finset.mem_insert_of_mem (hh hi)
  have hI₀:∀i∈I₀,wRow S vec1 i=0:=by
    intro i hi
    change i∈insert k pu6set730 at hi
    rw [←hplane,mem_plane730] at hi;exact hi
  have hn:∀i∈Finset.univ\I₀,wRow S vec1 i≠0:=by
    intro i hi hz0
    exact (Finset.mem_sdiff.mp hi).2 (by change i∈insert k pu6set730;rw [←hplane,mem_plane730];exact hz0)
  have hOnly:∀H⊆I₀,CAtom S.rotate.rotate H→H=B1set:=by
    intro H hsub hH
    obtain ⟨h3,a,r,ha,hr,hH⟩:=hH
    have hh:CAtom T.rotate.rotate H:=⟨h3,r,a,hr,ha,(reverse_beta730 T r a).symm.trans hH⟩
    rcases C.stations.allB H hh with rfl|rfl
    · have h0:0∈I₀:=hsub (by decide)
      have hh:=hI₀ 0 h0
      rw [rev730_known_row _ _ _ _ C.U0] at hh
      exact False.elim (vec2_ne730 (by simpa using hh))
    · rfl
  have hA1:activeSlice S (Matrix.vecMulVec ![1,1,0] vec1)=A1set:=
    (reverse_alpha730 T vec1 ![1,1,0]).trans C.stations.A1
  have hB1:activeSlice S.rotate.rotate (Matrix.vecMulVec ![1,0,1] vec1)=B1set:=
    (reverse_beta730 T vec1 ![1,0,1]).trans C.stations.B1
  have h3:(activeSlice S (Matrix.vecMulVec ![1,1,0] vec1)).card=3:=by rw [hA1];decide
  obtain ⟨E⟩:=exact_plane7_mixed730 h.reverse (by simp) ![1,1,0] vec1 ![1,0,1] vec1
    v110_ne730 vec1_ne730 v101_ne730 vec1_ne730 h3 I₀ B1set h7 hI₀ hn
    hB1 (by decide) hL (by simp [dotProduct,Fin.sum_univ_three,vec1]) hOnly
  obtain ⟨htline,hl,hA⟩:=chartOne_PU_zero_endpoint730 h C hz k hk E
  let q:Fin 3→K:=![0,C.d,1]
  have hq:q≠0:=by intro h0;have hh:=congrFun h0 2;simpa [q] using hh
  have hV6:S.V 6=Matrix.vecMulVec q vec1:=by
    change (T.V 6).transpose=_
    rw [C.V6,Matrix.transpose_vecMulVec]
  obtain ⟨p,hp,hα,hs⟩:=exact_seven_selector_literal_col h.reverse (by simp) ![1,1,0] vec1 q
    v110_ne730 vec1_ne730 hq h3 I₀ h7 hI₀ hn 6 (by rw [hA1];decide) hV6
  let A:=fun i=>S.alpha (Matrix.vecMulVec q p) i
  have hNo:(activeSlice S.rotate (Matrix.vecMulVec q p)).card≠3:=by
    intro hh
    have he:activeSlice S.rotate (Matrix.vecMulVec q p)=activeSlice T (Matrix.vecMulVec p q):=
      activeSlice_reverse_rotate_outer T p q
    have hat:CAtom T (activeSlice T (Matrix.vecMulVec p q)):=⟨by rwa [←he],p,q,hp,hq,rfl⟩
    have hm:6∈activeSlice S.rotate (Matrix.vecMulVec q p):=by
      simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
      change S.alpha (Matrix.vecMulVec q p) 6≠0
      rw [hα];exact one_ne_zero
    rw [he] at hm
    rcases C.stations.allC _ hat with he|he|he
    · rw [he] at hm;exact (by decide:6∉C0set) hm
    · rw [he] at hm;exact (by decide:6∉C1set) hm
    · rw [he] at hm;exact (by decide:6∉C2set) hm
  obtain ⟨hWL,hLI⟩:=exact_old_W_bank730 h.reverse ![1,0,1] vec1 v101_ne730 vec1_ne730 B1set hB1 (by decide)
  have hO:O=({9,10,11,k}:Finset (Fin 21)):=by
    ext i
    simp [O,I₀,pu6set730,B1set]
    have hk1:k≠1:=fun he=>hk (by simp [he])
    have hk3:k≠3:=fun he=>hk (by simp [he])
    have hk8:k≠8:=fun he=>hk (by simp [he])
    aesop
  have hWO:∀i∈O,S.W i∈pointBank E.t⊔K∙S.W 3:=by
    intro i hi
    rw [←hl,←E.hWspan]
    exact activeU_mem S.rotate.rotate O i hi
  have hd:Disjoint B1set O:=Finset.disjoint_sdiff
  have hun:I₀=B1set∪O:=by
    ext i
    change i∈I₀↔i∈B1set∪(I₀\B1set)
    constructor
    · intro hi
      by_cases hm:i∈B1set
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hm⟩)
    · intro hi
      rcases Finset.mem_union.mp hi with hm|hm
      · exact hL hm
      · exact (Finset.mem_sdiff.mp hm).1
  have hs':∀i∉insert 6 (B1set∪O),S.alpha (Matrix.vecMulVec q p) i=0:=by
    intro i hi
    have hh:i≠6∧i∉I₀:=by simpa [←hun] using hi
    exact hs i hh.2 hh.1
  have hX:S.V 6∈pointBank q:=by rw [hV6];exact pointBank_outer730 _ _
  obtain ⟨hf,ho,wr,hr⟩:=mixed_projected_relations730 h.reverse (by simp) q p ![1,0,1] E.t hq hp 2 one_ne_zero
    B1set O ⟨3,by decide⟩ 6 hd
    (pointBank_disjoint_of_distinct _ _ v101_ne730 E.ht (Ne.symm E.htline)) hWL hWO hLI E.hWli hX hs' hNo
  have h3a:A 3≠0:=by obtain ⟨j,s,hn⟩:=hf;exact left_ne_zero_of_mul hn
  have hOld:∀i∈({1,8}:Finset (Fin 21)),∀j s,A i*crossCol q 2 j s (T.V i).transpose=0:=by
    intro i hi j s
    have hiL:i∈B1set:=(show ({1,8}:Finset (Fin 21))⊆B1set by decide) hi
    have hne:i≠3:=fun he=>by subst i;exact (by decide:3∉({1,8}:Finset (Fin 21))) hi
    exact ho ⟨i,hiL⟩ (fun he=>hne (congrArg Subtype.val he)) j s
  have hRel:∀i∈({9,10,11,k}:Finset (Fin 21)),∃w:K,∀j s,
      A i*crossCol q 2 j s (T.V i).transpose=w*(A 3*crossCol q 2 j s (T.V 3).transpose):=by
    intro i hi
    have hiO:i∈O:=by rwa [hO]
    exact ⟨wr ⟨i,hiO⟩,hr ⟨i,hiO⟩⟩
  have hSupp:∀i∉({1,3,6,8,9,10,11,k}:Finset (Fin 21)),A i=0:=by
    intro i hi
    apply hs'
    rw [←hun]
    simpa [I₀,pu6set730,or_assoc,or_comm,or_left_comm] using hi
  obtain ⟨ha,hd',h1,h9,h10,h11⟩:=chartOne_PU_zero_projection730 h C hz k
    (by intro hm;exact hk ((show ({1,3,6,8,9,10,11}:Finset (Fin 21))⊆({1,3,6,8,9,10,11,12}:Finset (Fin 21)) by decide) hm)) p A (fun _=>rfl) h3a hOld hRel hSupp
  let G:=activeSlice S.rotate (Matrix.vecMulVec q p)
  let F:=insert k ({3,6,8,11}:Finset (Fin 21))
  have hsub:G⊆F:=by
    intro i hi
    have hn:A i≠0:=by
      simp only [G,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] at hi
      exact hi
    by_contra hnot
    have hh:i∉({1,3,6,8,9,10,11,k}:Finset (Fin 21))∨i=1∨i=9∨i=10:=by
      simp [F] at hnot
      by_cases hm:i∈({1,3,6,8,9,10,11,k}:Finset (Fin 21))
      · right;simp at hm;aesop
      · exact Or.inl hm
    rcases hh with hh|rfl|rfl|rfl
    · exact hn (hSupp i hh)
    · exact hn h1
    · exact hn h9
    · exact hn h10
  have hF:F.card=5:=by
    rw [Finset.card_insert_of_notMem]
    · decide
    · intro hm;exact hk ((show ({3,6,8,11}:Finset (Fin 21))⊆({1,3,6,8,9,10,11,12}:Finset (Fin 21)) by decide) hm)
  have h5:G.card≤5:=hF ▸ Finset.card_le_card hsub
  have hlow:3≤G.card:=rankOne_support_mass h.reverse.rotate q p hq hp
  have h4not:G.card≠4:=exact_noSupportFour h.reverse.rotate (by simp) q p hq hp
  have he:G.card=5:=by change G.card≠3 at hNo;omega
  have hGF:G=F:=Finset.eq_of_subset_of_card_le hsub (by rw [he,hF])
  exact chartOne_zero_rank5_terminal730 h C hz ha hd' p hp G rfl h5
    (by rw [hGF];simp [F]) (by rw [hGF];simp [F]) (by rw [hGF];simp [F])

#print axioms chartOne_zero_rank5_terminal730
#print axioms chartOne_PU_zero_exact7_terminal730
end M3Low223
