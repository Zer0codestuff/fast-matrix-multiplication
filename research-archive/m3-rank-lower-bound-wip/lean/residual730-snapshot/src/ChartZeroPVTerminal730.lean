import ChartZeroPVProjection730
import DummyAxisChoice730
import Chart730Incidence
import ExactPlaneSevenMixed
/-! Full generalized chart0 PV exact-seven terminal, including the
arbitrary z0 and covered-extra label 7 cases. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem chartZero_rank5_terminal730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730ZeroGeneral T)
    (p:Fin 3→K) (hp:p≠0) (hc:C.c=0)
    (G:Finset (Fin 21)) (hG:G=activeSlice T (Matrix.vecMulVec ![C.c,-1,1] p))
    (h5:G.card≤5) (h4:4∈G) (h6:6∈G) (h11:11∈G):False:=by
  let q:Fin 3→K:=![C.c,-1,1]
  have hq:q≠0:=by intro hz;have he:=congrFun hz 2;simpa [q] using he
  have hU:T.U 4∉pointBank q:=by
    intro hm
    rw [C.U4] at hm
    have hr:(![0,1,-C.b]:Fin 3→K)≠0:=by intro hz;have he:=congrFun hz 1;simpa using he
    obtain ⟨x,hx⟩:=Submodule.mem_span_singleton.mp (pointBank_outer_col730 vec1 _ q hr hm)
    have hx2:=congrFun hx 2
    have hx0:x=0:=by simpa [q,vec1] using hx2
    have hx1:=congrFun hx 1
    simpa [hx0,vec1] using hx1
  have hst:LinearIndependent K (![vec1,![0,C.d,1]]:Fin 2→Fin 3→K):=by
    apply Fintype.linearIndependent_iff.mpr
    intro c he j
    rw [Fin.sum_univ_two] at he
    have e2:=congrFun he 2
    have hc1:c 1=0:=by simpa [vec1] using e2
    have e1:=congrFun he 1
    have hc0:c 0=0:=by simpa [vec1,hc1] using e1
    fin_cases j <;> assumption
  have hx:(vec0:Fin 3→K)∉Submodule.span K (Set.range (![vec1,![0,C.d,1]]:Fin 2→Fin 3→K)):=by
    intro hm
    rw [pair_range730] at hm
    obtain ⟨u,v,he⟩:=Submodule.mem_span_pair.mp hm
    have hh:=congrFun he 0
    simpa [vec0,vec1] using hh
  exact native_rank_five_forbidden730 h q p vec1 vec2 vec1 ![0,C.d,1] vec0
    hq hp vec1_ne730 vec2_ne730 hst hx G hG h5 4 4 6 11 h4 h4 h6 h11 hU C.V4 C.V6 C.V11

theorem chartZero_PV_exact7_terminal730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730ZeroGeneral T)
    (k:Fin 21) (hk:k∉({2,4,6,8,9,10,11,12}:Finset (Fin 21)))
    (hplane:plane730 T.rotate.rotate vec0=insert k pv6set730):
    False:=by
  classical
  let S:=T.rotate.rotate
  let I₀:=insert k pv6set730
  let O:=I₀\A1set
  have h7:I₀.card=7:=by
    rw [Finset.card_insert_of_notMem (show k∉pv6set730 by intro hm;exact hk ((show pv6set730⊆({2,4,6,8,9,10,11,12}:Finset (Fin 21)) by decide) hm))]
    decide
  have hL:A1set⊆I₀:=by
    intro i hi
    have hh:A1set⊆pv6set730:=by decide
    exact Finset.mem_insert_of_mem (hh hi)
  have hI₀:∀i∈I₀,wRow S vec0 i=0:=by
    intro i hi
    change i∈insert k pv6set730 at hi
    rw [←hplane,mem_plane730] at hi;exact hi
  have hn:∀i∈Finset.univ\I₀,wRow S vec0 i≠0:=by
    intro i hi hz
    exact (Finset.mem_sdiff.mp hi).2 (by change i∈insert k pv6set730;rw [←hplane,mem_plane730];exact hz)
  have hOnly:∀H⊆I₀,CAtom S.rotate.rotate H→H=A1set:=by
    intro H hsub hH
    rcases C.stations.allA H hH with rfl|rfl
    · have h0:0∈I₀:=hsub (by decide)
      have hh:wRow S vec0 0=0:=hI₀ 0 h0
      rw [wRow_outer _ _ _ _ _ C.V0] at hh
      exact False.elim (vec0_ne730 (K:=K) (by simpa [dotProduct,Fin.sum_univ_three,vec0] using hh))
    · rfl
  have h3:(activeSlice S (Matrix.vecMulVec vec1 vec0)).card=3:=by rw [C.stations.B1];decide
  obtain ⟨E⟩:=exact_plane7_mixed730 h.rotate.rotate (by simp) vec1 vec0 vec1 ![1,1,0]
    vec1_ne730 vec0_ne730 vec1_ne730 v110_ne730 h3 I₀ A1set h7 hI₀ hn
    C.stations.A1 (by decide) hL (by simp [dotProduct,Fin.sum_univ_three,vec0,vec1]) hOnly
  obtain ⟨htline,hl,hb⟩:=chartZero_PV_endpoint730 h C k
    (by intro hm;exact hk ((show ({2,4,6,9,10,11,12}:Finset (Fin 21))⊆({2,4,6,8,9,10,11,12}:Finset (Fin 21)) by decide) hm)) E
  let q:Fin 3→K:=![C.c,-1,1]
  have hq:q≠0:=by intro hz;have he:=congrFun hz 2;simpa [q] using he
  obtain ⟨p,hp,hα,hs⟩:=exact_seven_selector_literal_col h.rotate.rotate (by simp) vec1 vec0 q
    vec1_ne730 vec0_ne730 hq h3 I₀ h7 hI₀ hn 8 (by rw [C.stations.B1];decide) C.U8
  let A:=fun i=>T.gamma (Matrix.vecMulVec q p) i
  have hNo:(activeSlice S.rotate (Matrix.vecMulVec q p)).card≠3:=by
    intro hh
    have hat:CAtom T (activeSlice T (Matrix.vecMulVec q p)):=⟨hh,q,p,hq,hp,rfl⟩
    have hm:8∈activeSlice T (Matrix.vecMulVec q p):=by
      simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
      change S.alpha (Matrix.vecMulVec q p) 8≠0
      rw [hα];exact one_ne_zero
    rcases C.stations.allC _ hat with he|he|he
    · rw [he] at hm;exact (by decide:8∉C0set) hm
    · rw [he] at hm;exact (by decide:8∉C1set) hm
    · rw [he] at hm;exact (by decide:8∉C2set) hm
  obtain ⟨hWL,hLI⟩:=exact_old_W_bank730 h.rotate.rotate vec1 ![1,1,0] vec1_ne730 v110_ne730 A1set C.stations.A1 (by decide)
  have hO:O=({9,10,11,k}:Finset (Fin 21)):=by
    ext i
    simp [O,I₀,pv6set730,A1set]
    have hk2:k≠2:=fun he=>hk (by simp [he])
    have hk4:k≠4:=fun he=>hk (by simp [he])
    have hk6:k≠6:=fun he=>hk (by simp [he])
    aesop
  have hWO:∀i∈O,S.W i∈pointBank E.t⊔K∙S.W 4:=by
    intro i hi
    rw [←hl,←E.hWspan]
    exact activeU_mem S.rotate.rotate O i hi
  have hd:Disjoint A1set O:=Finset.disjoint_sdiff
  have hun:I₀=A1set∪O:=by
    ext i
    change i∈I₀↔i∈A1set∪(I₀\A1set)
    constructor
    · intro hi
      by_cases hm:i∈A1set
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hm⟩)
    · intro hi
      rcases Finset.mem_union.mp hi with hm|hm
      · exact hL hm
      · exact (Finset.mem_sdiff.mp hm).1
  have hs':∀i∉insert 8 (A1set∪O),S.alpha (Matrix.vecMulVec q p) i=0:=by
    intro i hi
    have hh:i≠8∧i∉I₀:=by simpa [←hun] using hi
    exact hs i hh.2 hh.1
  have hX:S.V 8∈pointBank q:=by
    change T.U 8∈pointBank q
    rw [C.U8];exact pointBank_outer730 _ _
  obtain ⟨hf,ho,wr,hr⟩:=mixed_projected_relations730 h.rotate.rotate (by simp) q p vec1 E.t hq hp 2 one_ne_zero
    A1set O ⟨4,by decide⟩ 8 hd
    (pointBank_disjoint_of_distinct _ _ vec1_ne730 E.ht (Ne.symm E.htline)) hWL hWO hLI E.hWli hX hs' hNo
  have h4:A 4≠0:=by
    obtain ⟨j,s,hn⟩:=hf
    exact left_ne_zero_of_mul hn
  have hOld:∀i∈({2,6}:Finset (Fin 21)),∀j s,A i*crossCol q 2 j s (T.U i)=0:=by
    intro i hi j s
    have hiL:i∈A1set:=(show ({2,6}:Finset (Fin 21))⊆A1set by decide) hi
    have hne:i≠4:=fun he=>by subst i;exact (by decide:4∉({2,6}:Finset (Fin 21))) hi
    exact ho ⟨i,hiL⟩ (fun he=>hne (congrArg Subtype.val he)) j s
  have hRel:∀i∈({9,10,11,k}:Finset (Fin 21)),∃w:K,∀j s,
      A i*crossCol q 2 j s (T.U i)=w*(A 4*crossCol q 2 j s (T.U 4)):=by
    intro i hi
    have hiO:i∈O:=by rwa [hO]
    exact ⟨wr ⟨i,hiO⟩,hr ⟨i,hiO⟩⟩
  have hSupp:∀i∉({2,4,6,8,9,10,11,k}:Finset (Fin 21)),A i=0:=by
    intro i hi
    apply hs'
    rw [←hun]
    simpa [I₀,pv6set730,or_assoc,or_comm,or_left_comm] using hi
  obtain ⟨hc,_,h2,h9,h10,h11⟩:=chartZero_PV_projection730 h C k
    (by intro hm;exact hk ((show ({2,4,6,8,9,10,11}:Finset (Fin 21))⊆({2,4,6,8,9,10,11,12}:Finset (Fin 21)) by decide) hm)) p hp A (fun _=>rfl) hα h4 hOld hRel hSupp
  let G:=activeSlice T (Matrix.vecMulVec q p)
  let F:=insert k ({4,6,8,11}:Finset (Fin 21))
  have hsub:G⊆F:=by
    intro i hi
    have hn:A i≠0:=by simpa [G,A,activeSlice] using hi
    by_contra hnot
    have hh:i∉({2,4,6,8,9,10,11,k}:Finset (Fin 21))∨i=2∨i=9∨i=10:=by
      simp [F] at hnot
      by_cases hm:i∈({2,4,6,8,9,10,11,k}:Finset (Fin 21))
      · right;simp at hm;aesop
      · exact Or.inl hm
    rcases hh with hh|rfl|rfl|rfl
    · exact hn (hSupp i hh)
    · exact hn h2
    · exact hn h9
    · exact hn h10
  have hF:F.card=5:=by
    rw [Finset.card_insert_of_notMem]
    · decide
    · intro hm;exact hk ((show ({4,6,8,11}:Finset (Fin 21))⊆({2,4,6,8,9,10,11,12}:Finset (Fin 21)) by decide) hm)
  have h5:G.card≤5:=hF ▸ Finset.card_le_card hsub
  have hlow:3≤G.card:=rankOne_support_mass h q p hq hp
  have h4not:G.card≠4:=exact_noSupportFour h (by simp) q p hq hp
  have he:G.card=5:=by change G.card≠3 at hNo;omega
  have hGF:G=F:=Finset.eq_of_subset_of_card_le hsub (by rw [he,hF])
  exact chartZero_rank5_terminal730 h C p hp hc G rfl h5
    (by rw [hGF];simp [F]) (by rw [hGF];simp [F]) (by rw [hGF];simp [F])

#print axioms chartZero_rank5_terminal730
#print axioms chartZero_PV_exact7_terminal730
end M3Low223
