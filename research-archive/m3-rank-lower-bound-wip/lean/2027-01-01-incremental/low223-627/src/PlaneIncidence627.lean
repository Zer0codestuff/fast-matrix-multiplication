import ChartNormalize627
import UnknownNormal627
import PlaneSixExclusion730
import PhysicalCompanionContains
/-! All four one-miss planes have the same proven incidence interface.
The three C atoms of the subsequent rotation are explicitly enumerated. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K]

structure PlaneIncidence627 (S:Tape730 (K:=K)) where
  a:Vec3 K
  r:Vec3 K
  t:Vec3 K
  b:Vec3 K
  t':Vec3 K
  b':Vec3 K
  ha:a≠0
  hr:r≠0
  ht:t≠0
  hb:b≠0
  ht':t'≠0
  hb':b'≠0
  I5:Finset (Fin 21)
  L:Finset (Fin 21)
  Lmiss:Finset (Fin 21)
  Lother:Finset (Fin 21)
  h5:I5.card=5
  h3:L.card=3
  hmiss3:Lmiss.card=3
  hother3:Lother.card=3
  hI5:∀i∈I5,wRow S r i=0
  hL:activeSlice S (Matrix.vecMulVec a r)=L
  hmiss:activeSlice S.rotate.rotate (Matrix.vecMulVec t b)=Lmiss
  hother:activeSlice S.rotate.rotate (Matrix.vecMulVec t' b')=Lother
  hsub:Lmiss⊆I5
  horth:dotProduct r t=0
  hdisj:Disjoint Lmiss Lother
  allB:∀H,CAtom S.rotate.rotate H→H=Lmiss∨H=Lother
  i:Fin 21
  X:Fin 21
  hi:i∈L
  hiOther:i∈Lother
  hX:X∈L
  C0:Finset (Fin 21)
  C1:Finset (Fin 21)
  C2:Finset (Fin 21)
  allA:∀H,CAtom S.rotate H→H=C0∨H=C1∨H=C2
  a0:Vec3 K
  r0:Vec3 K
  ha0:a0≠0
  hr0:r0≠0
  hC0:activeSlice S.rotate (Matrix.vecMulVec a0 r0)=C0
  a1:Vec3 K
  r1:Vec3 K
  ha1:a1≠0
  hr1:r1≠0
  hC1:activeSlice S.rotate (Matrix.vecMulVec a1 r1)=C1
  a2:Vec3 K
  r2:Vec3 K
  ha2:a2≠0
  hr2:r2≠0
  hC2:activeSlice S.rotate (Matrix.vecMulVec a2 r2)=C2
  hC13:C1.card=3
  hC23:C2.card=3
  hC01:Disjoint C0 C1
  hC12:Disjoint C1 C2
  hC2miss:Disjoint C2 Lmiss
  hC2orth:dotProduct r2 a=0
  hCall:C0∪C1∪C2⊆assigned627
  hXold:X∉C0∪C1∪C2
  hC03:C0.card=3
  h02:Disjoint C2 C0
  j0:Fin 21
  j1:Fin 21
  k:Fin 21
  hj0:j0∈C0
  hj0L:j0∈L
  hj1:j1∈C1
  hj1L:j1∈L
  hk:k∈C0
  hkI:k∈I5
  hLparts:L={j0,j1,X}
  hC0single:∀i∉I5,i∈C0→i=j0
  hC1single:∀i∉I5,i∈C1→i=j1

namespace PlaneIncidence627
variable {S:Tape730 (K:=K)} (P:PlaneIncidence627 S)

noncomputable def I:Finset (Fin 21):=plane730 S P.r

theorem hsub_I5:P.I5⊆P.I:=by intro i hi;exact (mem_plane730 _ _ _).mpr (P.hI5 i hi)

theorem hplane:∀i∈P.I,wRow S P.r i=0:=fun i hi=>(mem_plane730 _ _ _).mp hi

theorem hn:∀i∈Finset.univ\P.I,wRow S P.r i≠0:=by
  intro i hi hz;exact (Finset.mem_sdiff.mp hi).2 ((mem_plane730 _ _ _).mpr hz)

theorem old_disjoint:Disjoint P.L P.I:=by
  apply Finset.disjoint_left.mpr
  intro s hs hi
  exact old_station_crosses730 S P.a P.r s (P.hL.symm▸hs) hi

theorem hOnly:∀H⊆P.I,CAtom S.rotate.rotate H→H=P.Lmiss:=by
  intro H hh hH
  rcases P.allB H hH with he|he
  · exact he
  · have hi:P.i∈P.I:=hh (he.symm▸P.hiOther)
    exact False.elim (old_station_crosses730 S P.a P.r P.i (P.hL.symm▸P.hi) hi)

theorem hXJ:P.X∈Finset.univ\P.I:=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hi=>Finset.disjoint_left.mp P.old_disjoint P.hX hi⟩

theorem hRank [IsAlgClosed K] [DecidableEq K] (h:S.BrentExact) (h6:P.I.card≤6):
    Module.finrank K (exteriorBeta S P.r (Finset.univ\P.I)).range=5:=by
  exact plane_small_projected_rank730 h P.r P.t P.b P.hr P.ht P.hb P.I P.Lmiss h6
    P.hmiss P.hmiss3 (P.hsub.trans P.hsub_I5) P.horth P.hOnly

theorem exact6 [IsAlgClosed K] [DecidableEq K] (h:S.BrentExact) (h6:P.I.card=6)
    (hNoSel:∀q p:Vec3 K,q≠0→p≠0→S.alpha (Matrix.vecMulVec q p) P.X=1→
      (∀i∉P.I,i≠P.X→S.alpha (Matrix.vecMulVec q p) i=0)→False):False:=by
  exact exact_six_exclusion730 h P.a P.r P.t P.b P.t' P.b' P.ha P.hr P.ht P.hb P.ht' P.hb'
    P.I P.L P.Lmiss h6 P.hplane P.hn P.hL P.h3 P.hmiss P.hmiss3
    (P.hsub.trans P.hsub_I5) P.horth P.hOnly
    (by rw [P.hother];exact P.hother3) (by rw [P.hmiss,P.hother];exact P.hdisj)
    P.i P.hi (P.hother.symm▸P.hiOther) P.X P.hX P.hXJ hNoSel
    P.C0 P.C1 P.C2 P.allA P.a0 P.r0 P.ha0 P.hr0 P.hC0 P.hC03 P.h02
    P.j0 P.j1 P.k P.hj0 P.hj0L P.hj1 P.hj1L P.hk (P.hsub_I5 P.hkI)

theorem exact8 [IsAlgClosed K] [DecidableEq K] (h:S.BrentExact) (h8:P.I.card=8):False:=by
  classical
  have hc:(P.I∪P.L).card≤11:=by
    have hh:=Finset.card_union_le P.I P.L
    rw [h8,P.h3] at hh
    exact hh
  have hex:∃i:Fin 21,i∉P.I∪P.L:=by
    by_contra! hno
    have hu:Finset.univ⊆P.I∪P.L:=fun i _=>hno i
    have hp:=Finset.card_le_card hu
    simp at hp
    omega
  obtain ⟨j,hj⟩:=hex
  obtain ⟨G,w,hw,hGc,hdis,hLG,hjG,hbank⟩:=
    exact_companion_containing_label h (by simp) P.a P.r P.ha P.hr
      (by rw [P.hL];exact P.h3) P.I h8 P.hplane j
      (fun hi=>hj (Finset.mem_union_left _ hi)) (by rw [P.hL];exact fun hi=>hj (Finset.mem_union_right _ hi))
  rw [P.hL] at hLG
  have hplane':∀i∈G,wRow S.rotate w i=0:=by
    intro i hi
    exact (wRow_eq_zero_iff S.rotate w i).mpr (hbank i hi)
  have hc2:Module.finrank K (dotLin w).ker=2:=by
    have hh:=nonzeroForm_ker_finrank (dotLin w) (fun hz=>hw (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card] at hh
    simp at hh
    omega
  have hcap:=exact_plane_capacity8 h (by simp) (dotLin w).ker hc2 (plane730 S.rotate w)
    (fun i hi=>(wRow_eq_zero_iff S.rotate w i).mp ((mem_plane730 _ _ _).mp hi))
  have hn':∀i∈Finset.univ\G,wRow S.rotate w i≠0:=by
    intro i hi hz
    have hsub:insert i G⊆plane730 S.rotate w:=by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact (mem_plane730 _ _ _).mpr hz
      · exact (mem_plane730 _ _ _).mpr (hplane' k hk)
    have h9:=Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2,hGc] at h9
    omega
  have hF:activeSlice S.rotate.rotate (Matrix.vecMulVec P.t P.b)⊆Finset.univ\G:=by
    intro i hi
    have him:i∈P.I:=P.hsub_I5 (P.hsub (P.hmiss▸hi))
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hg=>Finset.disjoint_left.mp hdis hg him⟩
  have hkG:P.k∉G:=fun hg=>Finset.disjoint_left.mp hdis hg (P.hsub_I5 P.hkI)
  exact companion_octa_cross_impossible730 h.rotate w hw G hGc hplane' hn'
    P.t P.b P.t' P.b' P.ht P.hb P.ht' P.hb'
    (by rw [P.hmiss];exact P.hmiss3) (by rw [P.hother];exact P.hother3)
    (by rw [P.hmiss,P.hother];exact P.hdisj)
    hF P.i (hLG P.hi) (P.hother.symm▸P.hiOther)
    P.C0 P.C1 P.C2 P.allA P.a0 P.r0 P.ha0 P.hr0 P.hC0 P.hC03 P.h02
    P.j0 P.j1 P.k P.hj0 (hLG P.hj0L) P.hj1 (hLG P.hj1L) P.hk hkG

theorem plane_count [IsAlgClosed K] [DecidableEq K] (h:S.BrentExact):5≤P.I.card∧P.I.card≤7:=by
  have h5:=Finset.card_le_card P.hsub_I5
  rw [P.h5] at h5
  have hc2:Module.finrank K (dotLin P.r).ker=2:=by
    have hh:=nonzeroForm_ker_finrank (dotLin P.r) (fun hz=>P.hr (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card] at hh
    simp at hh
    omega
  have hcap:=exact_plane_capacity8 h.rotate.rotate (by simp) (dotLin P.r).ker hc2 P.I
    (fun i hi=>(wRow_eq_zero_iff S P.r i).mp (P.hplane i hi))
  refine ⟨h5,?_⟩
  by_contra! hn
  exact P.exact8 h (by omega)

end PlaneIncidence627
#print axioms PlaneIncidence627.hRank
#print axioms PlaneIncidence627.exact6
#print axioms PlaneIncidence627.exact8
#print axioms PlaneIncidence627.plane_count
end M3Low627
