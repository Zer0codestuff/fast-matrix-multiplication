import SevenAxisModes627
/-! In a covered mixed plane the new slots are cut from the
unknown bank, except possibly the opposite station solo.
All incidence is literal. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem trace_outer_outer627 (a r v s:Vec3 K):
    tracePairLin (Matrix.vecMulVec a r) (Matrix.vecMulVec v s)=
      dotProduct r v*dotProduct s a:=by
  change (∑i:Fin 3,∑j:Fin 3,(a i*r j)*(v j*s i))=dotProduct r v*dotProduct s a
  simp [dotProduct,Fin.sum_univ_three] <;> ring

theorem wRow_outer627 (T:Tape730 (K:=K)) (i:Fin 21) (a r s:Vec3 K)
    (h:T.W i=Matrix.vecMulVec a s):
    wRow T r i=dotProduct r a•s:=by
  rw [wRow,h,Matrix.vecMul_vecMulVec] <;> rfl

theorem PlaneIncidence627.other_misses_plane {S:Tape730 (K:=K)} (P:PlaneIncidence627 S)
    (h:S.BrentExact) (hn:dotProduct P.r P.t'≠0):
    Disjoint P.Lother P.I:=by
  classical
  apply Finset.disjoint_left.mpr
  intro i hiL hiI
  have hb:=rankOne_support3_bank h.rotate.rotate P.t' P.b' P.ht' P.hb' (by simp)
    (by rw [P.hother];exact P.hother3)
  have hw:S.W i∈pointBank P.t':=by
    rw [←hb];exact activeU_mem S.rotate.rotate _ _ (P.hother.symm▸hiL)
  obtain ⟨s,hs⟩:=pointBank_outer_exists P.t' (S.W i) hw
  have hz:=P.hplane i hiI
  rw [wRow_outer627 S i P.t' P.r s hs] at hz
  have hs0:s=0:=(smul_eq_zero.mp hz).resolve_left hn
  apply minimal_U_nonzero (exact_minimal21 h.rotate.rotate (by simp)) i
  change S.W i=0
  rw [hs,hs0,Matrix.vecMulVec_zero]

structure OppositeData627 {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    (E:SixData627 D) where
  a:Vec3 K
  r:Vec3 K
  ha:a≠0
  hr:r≠0
  L:Finset (Fin 21)
  X:Fin 21
  hL:activeSlice S (Matrix.vecMulVec a r)=L
  hX:X∈L
  hXold:X∈assigned627
  hcross:dotProduct P.r P.t'≠0
  hComplement:∀i∈assigned627,i∉P.I5→i∉P.L→i∉P.Lother→i∉P.C2→i=X
  hExtras:∀i∈D.O,i∉L
  hOtherCover:∀i∈L,i≠X→i∈P.Lother∨i∈P.C2
  hAxis:dotProduct r (vec2:Vec3 K)=0
  hRow:dotProduct P.r1 a=0

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E) (A:OppositeData627 E)

theorem cut_not_I5 (i:Fin 21) (hi:i∈Q.cut):i∉P.I5:=by
  rw [D.hO]
  intro hm
  rcases Finset.mem_union.mp hm with hm|hm
  · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2 hm
  · exact (Finset.mem_sdiff.mp hi).2 hm

theorem cut_known_is_X (h:S.BrentExact) (hcov:Q.M.l=E.l1∨Q.M.l=E.l2)
    (i:Fin 21) (hi:i∈Q.cut) (hiA:i∈assigned627):i=A.X:=by
  have hiI:i∈P.I:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
  apply A.hComplement _ hiA (Q.cut_not_I5 i hi)
  · intro hm;exact Finset.disjoint_left.mp P.old_disjoint hm hiI
  · intro hm;exact Finset.disjoint_left.mp (P.other_misses_plane h A.hcross) hm hiI
  · intro hm;exact Q.covered_missing_excluded h hcov i hiI hm

theorem cut_if_X_absent (h:S.BrentExact) (hcov:Q.M.l=E.l1∨Q.M.l=E.l2)
    (hx:A.X∉Q.cut):
    Q.cut⊆unknown627:=by
  intro i hi
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hiA
  exact hx ((Q.cut_known_is_X A h hcov i hi hiA)▸hi)

theorem cut_if_X_present (h:S.BrentExact) (hcov:Q.M.l=E.l1∨Q.M.l=E.l2)
    (hx:A.X∈Q.cut):
    ∃j∈unknown627,Q.cut={A.X,j}:=by
  classical
  have hc:(Q.cut.erase A.X).card=1:=by rw [Finset.card_erase_of_mem hx,Q.cut_card]
  obtain ⟨j,hj⟩:=Finset.card_eq_one.mp hc
  have hj':j∈Q.cut.erase A.X:=by rw [hj];simp
  have hju:j∈unknown627:=by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hm
    exact (Finset.mem_erase.mp hj').1 (Q.cut_known_is_X A h hcov j (Finset.mem_erase.mp hj').2 hm)
  exact ⟨j,hju,by rw [←Finset.insert_erase hx,hj]⟩


end SevenBase627
#print axioms trace_outer_outer627
#print axioms PlaneIncidence627.other_misses_plane
#print axioms SevenBase627.cut_known_is_X
end M3Low627
