import CWeighted233Proof10
import PhysicalBroadPartial

/-! Canonical source body: Weighted233ChartFromNormal -/

/-! The normalized actual station tape is exactly a chart tape after
the full literal 21-label equivalence and exact per-term scaling.
Exhaustiveness of the two A atoms excludes any actual A atom using
one of the seven truly unknown labels. -/
namespace M3Weighted233
open M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns233}

theorem reindex_Aatom_old {J:Type*} [Fintype J] [DecidableEq J]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (e:J≃I)
    (G:Finset J) (h:CAtom (T.reindex e).rotate G):
    CAtom T.rotate (G.map e.toEmbedding):=by
  rcases h with ⟨hc,q,p,hq,hp,hs⟩
  refine ⟨by simpa using hc,q,p,hq,hp,?_⟩
  ext i
  obtain ⟨j,rfl⟩:=e.surjective i
  rw [Finset.mem_map]
  constructor
  · intro hm
    have hh:j∈activeSlice (T.reindex e).rotate (Matrix.vecMulVec q p):=by
      simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] at hm ⊢
      exact hm
    rw [hs] at hh
    exact ⟨j,hh,rfl⟩
  · rintro ⟨k,hk,hkj⟩
    have he:k=j:=e.injective hkj
    subst k
    rw [←hs] at hk
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    exact hk

theorem assigned_of_A_mem (F:StationFamilies I ns233) (j:Fin 2) (x:I)
    (h:x∈F.supports 0 j):assigned ns233 (F.label x)=true:=by
  have hs:∀a<3,ns233.size a≤5:=by
    intro a ha;have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;>decide
  have he:labAt (F.label x) 0=j:=(F.label_mem hs 0 j x (by decide) j.isLt).mpr h
  have hlt:labAt (F.label x) 0<ns233.size 0:=he.symm ▸ j.isLt
  have hh:has ns233 0 (F.label x)=true:=decide_eq_true hlt
  simp [assigned,hh]

theorem tape_eq_of_fields {J:Type*}
    (T S:MatrixTape K (Fin 3) (Fin 3) (Fin 3) J)
    (hU:T.U=S.U) (hV:T.V=S.V) (hW:T.W=S.W):T=S:=by
  cases T;cases S;simp_all

set_option maxHeartbeats 600000 in
theorem chart_from_normal (N:Normal233 (K:=K) F) (L:Labeling233 F)
    (hI:Fintype.card I≤21):
    ∃C:Chart K,C.P.a≠0∧1+C.P.a≠0∧C.tape.BrentExact∧C.oldAExact∧C.noAUnknown:=by
  classical
  have hI21:Fintype.card I=21:=by have hh:=N.exact.length_ge_twenty_one;omega
  let D:=triDataOf N L hI
  choose t ht using tri_can_scale D
  choose a ha using aSolo_can_scale D hI
  choose b hb using bSolo_can_scale D hI
  choose c hc using cSolo_can_scale D hI
  let E:=L.indexEquiv hI21
  let Scl:Slots→TermScale K
    | .inl j=>t j
    | .inr (.inl j)=>if hj:j.val<2 then a ⟨j.val,hj⟩ else identityScale
    | .inr (.inr (.inl j))=>b j
    | .inr (.inr (.inr j))=>c j
  let U':Slots→K:=fun j=>(Scl j).u
  let V':Slots→K:=fun j=>(Scl j).v
  let W':Slots→K:=fun j=>(Scl j).w
  let S:=scaleTape (N.T.reindex E) U' V' W'
  have hS:S.BrentExact:=scaleTape_exact (N.exact.reindex E) U' V' W' (fun j=>(Scl j).unit)
  have heT:∀j:Fin 6,E (triSlot j)=L.designated (triLab j):=
    fun j=>L.indexEquiv_known hI21 _ _ rfl
  have heA:∀j:Fin 2,E (resSlot ⟨j.val,by omega⟩)=L.designated (aSoloLab j):=by
    intro j
    apply L.indexEquiv_known hI21
    simp [encodeSlot,aSoloLab,j.isLt]
  have heB:∀j:Fin 3,E (bSlot j)=L.designated (bSoloLab j):=
    fun j=>L.indexEquiv_known hI21 _ _ rfl
  have heC:∀j:Fin 3,E (cSlot j)=L.designated (cSoloLab j):=
    fun j=>L.indexEquiv_known hI21 _ _ rfl
  have hTu:∀j:Fin 6,S.U (triSlot j)=D.P.triU j:=by
    intro j;change (t j).u • N.T.U (E (triSlot j))=_
    rw [heT];exact (ht j).1
  have hTv:∀j:Fin 6,S.V (triSlot j)=D.P.triV j:=by
    intro j;change (t j).v • N.T.V (E (triSlot j))=_
    rw [heT];exact (ht j).2.1
  have hTw:∀j:Fin 6,S.W (triSlot j)=D.P.triW j:=by
    intro j;change (t j).w • N.T.W (E (triSlot j))=_
    rw [heT];exact (ht j).2.2
  have hBu:∀j:Fin 3,S.U (bSlot j)=D.P.bSoloU j:=by
    intro j;change (b j).u • N.T.U (E (bSlot j))=_
    rw [heB];exact (hb j).1
  have hBw:∀j:Fin 3,S.W (bSlot j)=D.P.bSoloW j:=by
    intro j;change (b j).w • N.T.W (E (bSlot j))=_
    rw [heB];exact (hb j).2
  have hCu:∀j:Fin 3,S.U (cSlot j)=D.P.cSoloU j:=by
    intro j;change (c j).u • N.T.U (E (cSlot j))=_
    rw [heC];exact (hc j).1
  have hCv:∀j:Fin 3,S.V (cSlot j)=D.P.cSoloV j:=by
    intro j;change (c j).v • N.T.V (E (cSlot j))=_
    rw [heC];exact (hc j).2
  let C:Chart K:=⟨D.P,⟨S.U ∘ resSlot,S.V ∘ resSlot,S.W ∘ resSlot⟩,
    S.V ∘ bSlot,S.W ∘ cSlot⟩
  have hCS:C.tape=S:=by
    apply tape_eq_of_fields
    · funext j
      rcases j with j|j
      · exact (hTu j).symm
      · rcases j with j|j
        · rfl
        · rcases j with j|j
          · exact (hBu j).symm
          · exact (hCu j).symm
    · funext j
      rcases j with j|j
      · exact (hTv j).symm
      · rcases j with j|j
        · rfl
        · rcases j with j|j
          · rfl
          · exact (hCv j).symm
    · funext j
      rcases j with j|j
      · exact (hTw j).symm
      · rcases j with j|j
        · rfl
        · rcases j with j|j
          · exact (hBw j).symm
          · rfl
  refine ⟨C,N.aNZ,N.a1NZ,hCS.symm ▸ hS,?_,?_⟩
  · intro j
    have hj:j.val<2:=j.isLt
    have hj':j.val≤1:=by omega
    constructor
    · change S.V (resSlot ⟨j.val,by omega⟩)=_
      change (Scl (resSlot ⟨j.val,by omega⟩)).v • N.T.V (E (resSlot ⟨j.val,by omega⟩))=_
      rw [heA]
      simpa [Scl,resSlot,hj,hj',Fin.eta, C, Normal233.V] using (ha j).1
    · change S.W (resSlot ⟨j.val,by omega⟩)=_
      change (Scl (resSlot ⟨j.val,by omega⟩)).w • N.T.W (E (resSlot ⟨j.val,by omega⟩))=_
      rw [heA]
      simpa [Scl,resSlot,hj,hj',Fin.eta, C, Normal233.W] using (ha j).2
  · intro G hG j hj hmem
    rw [hCS] at hG
    have hG':CAtom (N.T.reindex E).rotate G:=
      scaleTape_Aatom_old _ _ _ _ (fun j=>(Scl j).uNZ) G hG
    have hG'':CAtom N.T.rotate (G.map E.toEmbedding):=reindex_Aatom_old N.T E G hG'
    obtain ⟨i,hi⟩:=N.coverA _ hG''
    have hin:E (resSlot j)∈F.supports 0 i:=by
      rw [hi]
      exact Finset.mem_map.mpr ⟨resSlot j,hmem,rfl⟩
    have hyes:=assigned_of_A_mem F i _ hin
    have hno:=L.indexEquiv_unknown hI21 (resSlot j) ⟨j.val-2,by omega⟩ (by simp [encodeSlot,resSlot,not_lt.mpr hj])
    rw [hyes] at hno
    contradiction

#print axioms reindex_Aatom_old
#print axioms chart_from_normal
end M3Weighted233

/-! Canonical source body: Weighted233PhysicalChart -/

/-! The exact finite 233 residual is transported to the literal
weighted normal chart. This is the physical bridge, not yet a
contradiction for that chart. -/
namespace M3Weighted233
open M3Foundation M3Graph M3Atoms M3Native
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem physical233_exact_chart {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns233) (h:T.IsMinimal) (hI:Fintype.card I≤21):
    ∃C:Chart K,C.P.a≠0∧1+C.P.a≠0∧C.tape.BrentExact∧C.oldAExact∧C.noAUnknown:=by
  obtain ⟨g,hg,N',hN'⟩:=N.actual233_residual h hI
  have he:g=graph233:=by simpa [old233,graph233] using hg
  rw [he] at hN'
  let A:=axes233OfNumbering N' h hI
  let S:=A.normalize hN'
  let L:=Labeling233.ofGraph N'.family hN'
  exact chart_from_normal S L hI

#print axioms physical233_exact_chart
end M3Weighted233

/-! Canonical source body: Weighted233Terminal -/

/-! Sole residual 233 exclusion, from the exact weighted chart and
the physically numbered finite residual. The source retains arbitrary
a with a and 1+a nonzero, including characteristic two. -/
namespace M3Weighted233
open M3Foundation M3Graph
open scoped Classical
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem twoU_stars_exist (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j) (hc:C.Uall.card=2):
    ∃j k,C.uException j 1∧C.uException k 2:=by
  have hcount:=Uall_card C
  have h0:=(dense_zero_star_classes_empty C hT ha ha1 j hd).1
  rw [h0,Finset.card_empty,zero_add,hc] at hcount
  have h1:=Uset_cap C hT ha ha1 1
  have h2:=Uset_cap C hT ha ha1 2
  obtain ⟨l,hl⟩:=Finset.card_pos.mp (show 0<(C.Uset 1).card from by omega)
  obtain ⟨k,hk⟩:=Finset.card_pos.mp (show 0<(C.Uset 2).card from by omega)
  exact ⟨l,k,dense_all_uStar_exception C hT ha ha1 j hd l 1 (Finset.mem_filter.mp hl).2,
    dense_all_uStar_exception C hT ha ha1 j hd k 2 (Finset.mem_filter.mp hk).2⟩

theorem twoV_stars_exist (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j) (hc:C.Vall.card=2):
    ∃j k,C.vException j 1∧C.vException k 2:=by
  have hcount:=Vall_card C
  have h0:=(dense_zero_star_classes_empty C hT ha ha1 j hd).2
  rw [h0,Finset.card_empty,zero_add,hc] at hcount
  have h1:=Vset_cap C hT ha ha1 1
  have h2:=Vset_cap C hT ha ha1 2
  obtain ⟨l,hl⟩:=Finset.card_pos.mp (show 0<(C.Vset 1).card from by omega)
  obtain ⟨k,hk⟩:=Finset.card_pos.mp (show 0<(C.Vset 2).card from by omega)
  exact ⟨l,k,dense_all_vStar_exception C hT ha ha1 j hd l 1 (Finset.mem_filter.mp hl).2,
    dense_all_vStar_exception C hT ha ha1 j hd k 2 (Finset.mem_filter.mp hk).2⟩

theorem chart233_impossible (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown):False:=by
  obtain ⟨j,hd⟩:=dense_exists C hT ha ha1 hOld hNo
  by_cases hEx:∃k h,C.uException k h∨C.vException k h
  · obtain ⟨hm1,hm2,hU,hUcap,hV,hVcap,hcases⟩:=dense_exception_cases C hT ha ha1 hOld hNo j hd hEx
    rcases hcases with ⟨h0,hD,hUU,hVV⟩|⟨hM0,hUV⟩|⟨hM0,hD,hUU,hVV⟩|⟨hM0,hD,hUU,hVV⟩
    · obtain ⟨u1,u2,hu1,hu2⟩:=twoU_stars_exist C hT ha ha1 j hd hUU
      obtain ⟨v1,v2,hv1,hv2⟩:=twoV_stars_exist C hT ha ha1 j hd hVV
      have hh:C.Dset.card≤1:=Finset.card_le_one.mpr (by
        intro j hj k hk
        exact four_exceptions_dense_unique C hT ha ha1 u1 u2 v1 v2 j k hu1 hu2 hv1 hv2
          (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2)
      omega
    · obtain ⟨k,hk⟩:=Finset.card_pos.mp (show 0<(C.Mset 0).card from by omega)
      have hm:C.matching k 0:=(Finset.mem_filter.mp hk).2
      rcases hUV with hUU|hVV
      · obtain ⟨u1,u2,hu1,hu2⟩:=twoU_stars_exist C hT ha ha1 j hd hUU
        have h1:=(Uexception1_scalar C hT ha ha1 u1 hu1).1
        have h2:=(Uexception2_scalar C hT ha ha1 u2 hu2).1
        exact matching0_no_primary_shears_forbidden C hT ha ha1 j k hd hm h2 h1
      · obtain ⟨v1,v2,hv1,hv2⟩:=twoV_stars_exist C hT ha ha1 j hd hVV
        have h1:=(Vexception1_scalar C hT ha ha1 v1 hv1).1
        have h2:=(Vexception2_scalar C hT ha ha1 v2 hv2).1
        exact matching0_no_mirror_shears_forbidden C hT ha ha1 j k hd hm h2 h1
    · obtain ⟨k,h,hk⟩:=hEx
      exact double_matching_exception_forbidden C hT ha ha1 j k hd hM0 h hk
    · obtain ⟨k,hk⟩:=Finset.card_pos.mp (show 0<(C.Mset 0).card from by omega)
      have hm:C.matching k 0:=(Finset.mem_filter.mp hk).2
      obtain ⟨l,hl⟩:=Finset.card_pos.mp (show 0<C.Uall.card from by omega)
      obtain ⟨h,hh⟩:=(mem_three_union C.Uset l).mp hl
      have he:=dense_all_uStar_exception C hT ha ha1 j hd l h (Finset.mem_filter.mp hh).2
      have hex:=uException_index C hT ha ha1 l h he
      rcases hex with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact first_curve_forbidden C hT ha ha1 j k l hd hm he hD
      · exact second_curve_forbidden C hT ha ha1 j k l hd hm he hD
  · apply dense_no_exception_forbidden C hT ha ha1 hOld hNo j hd
    · intro k h he;exact hEx ⟨k,h,Or.inl he⟩
    · intro k h he;exact hEx ⟨k,h,Or.inr he⟩

theorem physical233_exclusion {I:Type*} [Fintype I] [DecidableEq I]
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns233) (h:T.IsMinimal) (hI:Fintype.card I≤21):False:=by
  obtain ⟨C,ha,ha1,hT,hOld,hNo⟩:=physical233_exact_chart N h hI
  exact chart233_impossible C hT ha ha1 hOld hNo

#print axioms chart233_impossible
#print axioms physical233_exclusion
end M3Weighted233
