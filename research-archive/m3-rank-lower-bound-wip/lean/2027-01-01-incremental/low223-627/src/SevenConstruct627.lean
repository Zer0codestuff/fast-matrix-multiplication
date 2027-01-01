import SevenData627
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem SevenBase627.exists_of_plane {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    (E:SixData627 D) (h:S.BrentExact) (h7:P.I.card=7):Nonempty (SevenBase627 E):=by
  classical
  have hq:D.q≠0:=fun hz=>D.hq (congrFun hz D.j0)
  obtain ⟨M⟩:=exact_plane7_mixed730 h (by simp) P.a P.r P.t P.b P.ha P.hr P.ht P.hb
    (by rw [P.hL];exact P.h3) P.I P.Lmiss h7 P.hplane P.hn P.hmiss P.hmiss3
    (P.hsub.trans P.hsub_I5) P.horth P.hOnly
  obtain ⟨p,hp,hx,hzero⟩:=exact_seven_selector_literal_col h (by simp) P.a P.r D.q
    P.ha P.hr hq (by rw [P.hL];exact P.h3) P.I h7 P.hplane P.hn P.X (P.hL.symm▸P.hX) D.hVX
  let O:=P.I\P.Lmiss
  have hsub:P.Lmiss⊆P.I:=P.hsub.trans P.hsub_I5
  have hun:P.Lmiss∪O=P.I:=by change P.Lmiss∪(P.I\P.Lmiss)=P.I;exact Finset.union_sdiff_of_subset hsub
  have hsup:∀i∉insert P.X (P.Lmiss∪O),S.alpha (Matrix.vecMulVec D.q p) i=0:=by
    intro i hi
    apply hzero i
    · rw [←hun];intro hm;exact hi (Finset.mem_insert_of_mem hm)
    · intro he;exact hi (he.symm▸Finset.mem_insert_self _ _)
  have hX:S.V P.X∈pointBank D.q:=by rw [D.hVX];exact pointBank_outer730 _ _
  obtain ⟨hWL,hLI⟩:=exact_old_W_bank730 h P.t P.b P.ht P.hb P.Lmiss P.hmiss P.hmiss3
  have hWO:∀i∈O,S.W i∈pointBank M.t⊔K∙S.W M.l:=by
    intro i hi
    rw [←M.hWspan]
    exact activeU_mem S.rotate.rotate _ i hi
  obtain ⟨hf,ho,w,hr⟩:=mixed_projected_relations730 h (by simp) D.q p P.t M.t hq hp D.j0 D.hq
    P.Lmiss O ⟨M.l,M.hl⟩ P.X (Finset.disjoint_sdiff)
    (pointBank_disjoint_of_distinct _ _ P.ht M.ht (Ne.symm M.htline)) hWL hWO hLI M.hWli hX hsup
    (P.selector_not_atom D.q p hq hp hx)
  refine ⟨⟨M,p,hp,hx,hsup,?_,?_,w,?_⟩⟩
  · intro hn
    obtain ⟨j,s,hne⟩:=hf
    exact hne (by simpa [projectedWord730_apply] using congrFun (congrFun hn j) s)
  · intro i hi hn
    ext j s
    exact ho ⟨i,hi⟩ (fun he=>hn (congrArg Subtype.val he)) j s
  · intro i;ext j s
    exact hr i j s

#print axioms SevenBase627.exists_of_plane
end M3Low627
