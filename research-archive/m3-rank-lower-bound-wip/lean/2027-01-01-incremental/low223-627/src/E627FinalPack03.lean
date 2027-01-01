import E627FinalPack02


/- Exact body of CrossOcta627.lean; original imports hoisted. -/
/-! An e-native plane in a cross match produces a saturated octad
in the reverse orientation. Propagation to the old C0 support
contradicts the defining station incidence. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem pointBank_to_plane627 (a r:Vec3 K) (h:dotProduct r a=0):
    pointBank (Q:=Fin 3) a≤columnBank (dotLin r).ker:=by
  intro M hm j
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hm j)
  change dotProduct r (fun i=>M i j)=0
  rw [←hc,dotProduct_smul,h,smul_zero]

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E) {A:OppositeData627R E} (N:ModeData627 A)

include N in
theorem e_native_octa (h:S.BrentExact) (h7:P.I.card=7) (h2:Q.M.l=E.l2)
    (hb:dotProduct P.a2 Q.M.b=0) (hOld:dotProduct P.a2 P.b=0)
    (hX:wRow S.reverse P.a2 A.X=0)
    (hXnot:A.X∉P.I5) (hj0:P.j0≠A.X):False:=by
  classical
  have hcut:Q.cut⊆unknown627:=(Q.e_native_result N h h2).2
  have hXI:A.X∉P.I:=by
    intro hi
    have hL:A.X∉P.Lmiss:=fun hm=>hXnot (P.hsub hm)
    have hD:A.X∉D.O:=fun hm=>hXnot (by rw [D.hO];exact Finset.mem_union_right _ hm)
    have hc:A.X∈Q.cut:=Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hL⟩,hD⟩
    exact (Finset.mem_sdiff.mp (hcut hc)).2 A.hXold
  have hrow:∀i∈P.Lmiss,S.U i∈rowOnlyBank (K∙P.b):=by
    intro i hi
    exact rankOne_support3_transpose_bank h.rotate.rotate P.t P.b P.ht P.hb (by simp)
      (by rw [P.hmiss];exact P.hmiss3) i (P.hmiss.symm▸hi)
  have hcOld:∀i∈P.Lmiss,(S.U i).transpose∈columnBank (dotLin P.a2).ker:=fun i hi=>
    pointBank_to_plane627 P.b P.a2 hOld (show (S.U i).transpose∈pointBank P.b from hrow i hi)
  have hspan:activeU S.rotate.rotate.reverse.rotate (P.I\P.Lmiss)≤columnBank (dotLin P.a2).ker:=by
    rw [Q.M.hUspan]
    exact sup_le (pointBank_to_plane627 Q.M.b P.a2 hb)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (hcOld _ Q.M.hl))
  have hplane:∀i∈insert A.X P.I,wRow S.reverse P.a2 i=0:=by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hX
    · apply (wRow_eq_zero_iff S.reverse P.a2 i).mpr
      by_cases hl:i∈P.Lmiss
      · exact hcOld _ hl
      · exact hspan (activeU_mem S.rotate.rotate.reverse.rotate _ _ (Finset.mem_sdiff.mpr ⟨hi,hl⟩))
  have hcard:(insert A.X P.I).card=8:=by rw [Finset.card_insert_of_notMem hXI,h7]
  have ho0:activeSlice S.reverse (Matrix.vecMulVec P.r0 P.a0)=P.C0:=
    (reverse_alpha730 S P.a0 P.r0).trans P.hC0
  have ho2:activeSlice S.reverse (Matrix.vecMulVec P.r2 P.a2)=P.C2:=
    (reverse_alpha730 S P.a2 P.r2).trans P.hC2
  have hsub:=exact_saturated_plane8_no_cross h.reverse (by simp)
    P.r2 P.r0 P.a2 P.a0 P.hr2 P.hr0 P.ha2 P.ha0
    (by rw [ho2];exact P.hC23) (by rw [ho0];exact P.hC03)
    (by rw [ho2,ho0];exact P.h02) (insert A.X P.I) hcard hplane
  have hm:P.j0∈insert A.X P.I:=hsub (ho0.symm▸P.hj0)
  rcases Finset.mem_insert.mp hm with he|he
  · exact hj0 he
  · exact Finset.disjoint_left.mp P.old_disjoint P.hj0L he

end SevenBase627
#print axioms pointBank_to_plane627
#print axioms SevenBase627.e_native_octa
end M3Low627

/- Exact body of CrossShared627.lean; original imports hoisted. -/
/-! Native cross coupling at the common literal solo. No independent
normalization of its scalar or of the two new endpoints is needed. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem gamma_nonzero_col627 {T:Tape730 (K:=K)} (a r v:Vec3 K) (i:Fin 21)
    (h:T.gamma (Matrix.vecMulVec a r) i≠0) (hW:T.W i∈pointBank v):
    dotProduct r v≠0:=by
  obtain ⟨s,hs⟩:=pointBank_outer_exists v (T.W i) hW
  intro hz;apply h
  change tracePairLin (Matrix.vecMulVec a r) (T.W i)=0
  rw [hs,trace_outer_outer627,hz,zero_mul]

theorem gamma_nonzero_row627 {T:Tape730 (K:=K)} (a r b:Vec3 K) (hb:b≠0) (i:Fin 21)
    (h:T.gamma (Matrix.vecMulVec a r) i≠0) (hW:T.W i∈rowOnlyBank (K∙b)):
    dotProduct b a≠0:=by
  obtain ⟨v,hv⟩:=rowBank_outer627 b hb (T.W i) hW
  intro hz;apply h
  change tracePairLin (Matrix.vecMulVec a r) (T.W i)=0
  rw [hv,trace_outer_outer627,hz,mul_zero]

theorem cross_shared_zero627 {T:Tape730 (K:=K)} (h:T.BrentExact) (v b:Vec3 K)
    (hv:v≠0) (hb:b≠0) (e f g:Fin 21)
    (he1:T.W e∈pointBank v) (he2:T.W e∈rowOnlyBank (K∙b))
    (hf:T.W f∈pointBank v) (hg:T.W g∈rowOnlyBank (K∙b))
    (a0 r0 a1 r1:Vec3 K)
    (h0:T.gamma (Matrix.vecMulVec a0 r0) g≠0)
    (h1:T.gamma (Matrix.vecMulVec a1 r1) f≠0)
    (hz0:T.gamma (Matrix.vecMulVec a0 r0) e=0)
    (hz1:T.gamma (Matrix.vecMulVec a1 r1) e=0):
    dotProduct r0 v=0∧dotProduct b a1=0:=by
  have he:T.W e∈pointBank v⊓rowOnlyBank (K∙b):=⟨he1,he2⟩
  rw [point_row_intersection730 v b hv hb] at he
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp he
  have hc0:c≠0:=by
    intro hz;apply minimal_U_nonzero (exact_minimal21 h.rotate.rotate (by simp)) e
    change T.W e=0
    simpa [hz] using hc.symm
  have hn0:=gamma_nonzero_row627 a0 r0 b hb g h0 hg
  have hn1:=gamma_nonzero_col627 a1 r1 v f h1 hf
  change tracePairLin (Matrix.vecMulVec a0 r0) (T.W e)=0 at hz0
  change tracePairLin (Matrix.vecMulVec a1 r1) (T.W e)=0 at hz1
  rw [←hc] at hz0 hz1
  simp only [map_smul,smul_eq_mul,trace_outer_outer627] at hz0 hz1
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_left hc0)).resolve_right hn0,
    (mul_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_left hc0)).resolve_left hn1⟩

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

theorem endpoint_support_pair:activeSlice S.rotate.rotate (Matrix.vecMulVec Q.M.t Q.M.b)=
    insert Q.M.l (D.O∪Q.cut):=by
  rw [Q.M.hsupport]
  congr 1
  change P.I\P.Lmiss=D.O∪((P.I\P.Lmiss)\D.O)
  exact (Finset.union_sdiff_of_subset Q.hOsub).symm

end SevenBase627

theorem two_common_native_label_impossible627 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p t b:Vec3 K) (e l:Fin 21) (hne:e≠l)
    (hInter:activeSlice T.rotate (Matrix.vecMulVec q p)∩activeSlice T.rotate.rotate (Matrix.vecMulVec t b)={e,l})
    (he:T.W e∈pointBank t) (hnot:T.W l∉pointBank t):False:=by
  classical
  let A:=Matrix.vecMulVec q p
  let B:=Matrix.vecMulVec t b
  let c:Fin 21→K:=fun i=>T.alpha A i*T.beta B i
  have he':B*A∈pointBank t:=by
    rw [show B=Matrix.vecMulVec t b from rfl,show A=Matrix.vecMulVec q p from rfl,Matrix.vecMulVec_mul_vecMulVec]
    exact pointBank_outer730 _ _
  have heq:=h.mul_eq A B
  have hs:∑i,c i•T.W i=c e•T.W e+c l•T.W l:=by
    have H:(∑i∈({e,l}:Finset (Fin 21)),c i•T.W i)=∑i,c i•T.W i:=by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hn
      have hc:c i=0:=by
        by_contra hc
        have ha:T.alpha A i≠0:=(mul_ne_zero_iff.mp hc).1
        have hb:T.beta B i≠0:=(mul_ne_zero_iff.mp hc).2
        have hm:i∈activeSlice T.rotate A∩activeSlice T.rotate.rotate B:=Finset.mem_inter.mpr
          ⟨by simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.alpha] using ha,by simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.beta] using hb⟩
        change i∈activeSlice T.rotate (Matrix.vecMulVec q p)∩activeSlice T.rotate.rotate (Matrix.vecMulVec t b) at hm
        exact hn (hInter▸hm)
      rw [hc,zero_smul]
    rw [←H]
    simp [Finset.sum_insert,hne]
  change ∑i,c i•T.W i=B*A at heq
  rw [hs] at heq
  have hcl:c l≠0:=by
    have hm:l∈activeSlice T.rotate A∩activeSlice T.rotate.rotate B:=by
      change l∈activeSlice T.rotate (Matrix.vecMulVec q p)∩activeSlice T.rotate.rotate (Matrix.vecMulVec t b)
      rw [hInter];simp
    exact mul_ne_zero
      (by simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.alpha] using (Finset.mem_inter.mp hm).1)
      (by simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.beta] using (Finset.mem_inter.mp hm).2)
  apply hnot
  apply (Submodule.smul_mem_iff _ hcl).mp
  have hx:c l•T.W l=B*A-c e•T.W e:=by rw [←heq];abel
  rw [hx]
  exact Submodule.sub_mem _ he' (Submodule.smul_mem _ _ he)

#print axioms gamma_nonzero_col627
#print axioms gamma_nonzero_row627
#print axioms cross_shared_zero627
#print axioms SevenBase627.endpoint_support_pair
#print axioms two_common_native_label_impossible627
end M3Low627

/- Exact body of CrossModeData627.lean; original imports hoisted. -/
/-! Final cross match. The e-native alternatives produce impossible
octads. In the f-native alternatives the two endpoints have exactly
two common old labels, forcing their new label to coincide. The two
remaining five-supported native tests then share four labels. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

def endpointKnown627 {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (A:OppositeData627R E):Finset (Fin 21):=
  insert E.l1 (insert A.X D.O)

def selectorKnown627 {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (A:OppositeData627R E):Finset (Fin 21):=
  insert P.X (insert E.l1 (insert A.X (P.Lmiss\{E.l1,E.l2})))

theorem SevenBase627.endpoint_f_native_known {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E) {A:OppositeData627R E} (j:Fin 21)
    (h1:Q.M.l=E.l1) (hc:Q.cut={A.X,j}):
    activeSlice S.rotate.rotate (Matrix.vecMulVec Q.M.t Q.M.b)=insert j (endpointKnown627 A):=by
  rw [Q.endpoint_support_pair,h1,hc]
  ext i;simp [endpointKnown627];tauto

theorem SevenBase627.selector_f_native_known {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E) {A:OppositeData627R E} (j:Fin 21) (h:S.BrentExact)
    (h1:Q.M.l=E.l1) (hc:Q.cut={A.X,j}):
    Q.G=insert j (selectorKnown627 A):=by
  rw [(Q.covered_support h (Or.inl h1)).1,h1,hc]
  ext i;simp [selectorKnown627,SevenBase627.solo];tauto

structure CrossGeometry627 {T:Tape730 (K:=K)} {P_A:PlaneIncidence627 T.reverse}
    {P_B:PlaneIncidence627 T.rotate.rotate} {D_A:FiveData627 P_A} {D_B:FiveData627 P_B}
    {E_A:SixData627 D_A} {E_B:SixData627 D_B}
    {A_A:OppositeData627R E_A} {A_B:OppositeData627R E_B}
    (N_A:ModeData627 A_A) (N_B:ModeData627 A_B) where
  he:E_A.e=E_B.e
  hfA:E_A.f∈P_B.C2
  hfB:E_B.f∈P_A.C2
  hZeroA:E_A.e∉P_A.C2
  hZeroB:E_A.e∉P_B.C2
  hOldA:dotProduct P_A.a2 P_A.b=0
  hOldB:dotProduct P_B.a2 P_B.b=0
  hX_A:wRow T.reverse.reverse P_A.a2 A_A.X=0
  hX_B:wRow T.rotate.rotate.reverse P_B.a2 A_B.X=0
  hXnot_A:A_A.X∉P_A.I5
  hXnot_B:A_B.X∉P_B.I5
  hj0_A:P_A.j0≠A_A.X
  hj0_B:P_B.j0≠A_B.X
  hEL:E_A.e≠E_A.l1
  hEndpoint: endpointKnown627 A_A∩endpointKnown627 A_B={E_A.e,E_A.l1}
  hEK_A:endpointKnown627 A_A⊆assigned627
  hEK_B:endpointKnown627 A_B⊆assigned627
  hSelU:(selectorKnown627 A_A∪selectorKnown627 A_B).card≤5
  hSelX:P_A.X∈assigned627
  hSelXnot:P_A.X∉selectorKnown627 A_B

structure CrossWitness627 {T:Tape730 (K:=K)} {P_A:PlaneIncidence627 T.reverse}
    {P_B:PlaneIncidence627 T.rotate.rotate} {D_A:FiveData627 P_A} {D_B:FiveData627 P_B}
    {E_A:SixData627 D_A} {E_B:SixData627 D_B}
    {A_A:OppositeData627R E_A} {A_B:OppositeData627R E_B}
    {N_A:ModeData627 A_A} {N_B:ModeData627 A_B} (C:CrossGeometry627 N_A N_B) where
  QA:SevenBase627 E_A
  QB:SevenBase627 E_B
  hA1:QA.M.l=E_A.l1
  hB1:QB.M.l=E_B.l1
  i:Fin 21
  j:Fin 21
  hi:i∈unknown627
  hj:j∈unknown627
  hcutA:QA.cut={A_A.X,i}
  hcutB:QB.cut={A_B.X,j}
  hWeA:T.W E_A.e∈pointBank QA.M.b

#print axioms SevenBase627.endpoint_f_native_known
#print axioms SevenBase627.selector_f_native_known
end M3Low627

/- Exact body of CrossModeWitness627.lean; original imports hoisted. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

namespace CrossGeometry627
variable {T:Tape730 (K:=K)} {P_A:PlaneIncidence627 T.reverse}
    {P_B:PlaneIncidence627 T.rotate.rotate} {D_A:FiveData627 P_A} {D_B:FiveData627 P_B}
    {E_A:SixData627 D_A} {E_B:SixData627 D_B}
    {A_A:OppositeData627R E_A} {A_B:OppositeData627R E_B}
    {N_A:ModeData627 A_A} {N_B:ModeData627 A_B} (C:CrossGeometry627 N_A N_B)

theorem cross_witness (h:T.BrentExact) (h7A:P_A.I.card=7) (h7B:P_B.I.card=7)
    (hnA:N_A.param≠0) (hnB:N_B.param≠0):Nonempty (CrossWitness627 C):=by
  classical
  obtain ⟨Q_A⟩:=SevenBase627.exists_of_plane E_A h.reverse h7A
  obtain ⟨Q_B⟩:=SevenBase627.exists_of_plane E_B h.rotate.rotate h7B
  have hcA:Q_A.M.l=E_A.l1∨Q_A.M.l=E_A.l2:=(Q_A.covered_iff_param N_A h.reverse).mpr hnA
  have hcB:Q_B.M.l=E_B.l1∨Q_B.M.l=E_B.l2:=(Q_B.covered_iff_param N_B h.rotate.rotate).mpr hnB
  obtain ⟨heA,hfA⟩:=Q_A.covered_extra_U_pure h.reverse hcA
  obtain ⟨heB,hfB⟩:=Q_B.covered_extra_U_pure h.rotate.rotate hcB
  change (T.W E_A.e).transpose∈rowOnlyBank (K∙Q_A.M.b) at heA
  change (T.W E_A.f).transpose∈rowOnlyBank (K∙Q_A.M.b) at hfA
  have hWeA:T.W E_A.e∈pointBank Q_A.M.b:=heA
  have hWfA:T.W E_A.f∈pointBank Q_A.M.b:=hfA
  change T.W E_B.e∈rowOnlyBank (K∙Q_B.M.b) at heB
  change T.W E_B.f∈rowOnlyBank (K∙Q_B.M.b) at hfB
  rw [←C.he] at heB
  have hCA:activeSlice T (Matrix.vecMulVec P_A.r2 P_A.a2)=P_A.C2:=
    (activeSlice_reverse_rotate_outer T P_A.r2 P_A.a2).symm.trans P_A.hC2
  have hCB:activeSlice T (Matrix.vecMulVec P_B.a2 P_B.r2)=P_B.C2:=P_B.hC2
  have h0:T.gamma (Matrix.vecMulVec P_A.r2 P_A.a2) E_B.f≠0:=by
    have hm:=hCA.symm▸C.hfB
    simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using hm
  have h1:T.gamma (Matrix.vecMulVec P_B.a2 P_B.r2) E_A.f≠0:=by
    have hm:=hCB.symm▸C.hfA
    simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using hm
  have hz0:T.gamma (Matrix.vecMulVec P_A.r2 P_A.a2) E_A.e=0:=by
    by_contra hn;apply C.hZeroA
    rw [←hCA];simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using hn
  have hz1:T.gamma (Matrix.vecMulVec P_B.a2 P_B.r2) E_A.e=0:=by
    by_contra hn;apply C.hZeroB
    rw [←hCB];simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using hn
  obtain ⟨hza,hzb⟩:=cross_shared_zero627 h Q_A.M.b Q_B.M.b Q_A.M.hb Q_B.M.hb
    E_A.e E_A.f E_B.f hWeA heB hWfA hfB P_A.r2 P_A.a2 P_B.a2 P_B.r2 h0 h1 hz0 hz1
  have hA1:Q_A.M.l=E_A.l1:=by
    rcases hcA with h1|h2
    · exact h1
    · exact False.elim (Q_A.e_native_octa N_A h.reverse h7A h2 hza C.hOldA C.hX_A C.hXnot_A C.hj0_A)
  have hB1:Q_B.M.l=E_B.l1:=by
    rcases hcB with h1|h2
    · exact h1
    · exact False.elim (Q_B.e_native_octa N_B h.rotate.rotate h7B h2
        (by rwa [dotProduct_comm]) C.hOldB C.hX_B C.hXnot_B C.hj0_B)
  obtain ⟨_,i,hi,hcutA⟩:=Q_A.f_native_result N_A h.reverse hA1
  obtain ⟨_,j,hj,hcutB⟩:=Q_B.f_native_result N_B h.rotate.rotate hB1
  exact ⟨⟨Q_A,Q_B,hA1,hB1,i,j,hi,hj,hcutA,hcutB,hWeA⟩⟩

end CrossGeometry627
#print axioms CrossGeometry627.cross_witness
end M3Low627
