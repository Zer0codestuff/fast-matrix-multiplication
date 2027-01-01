import OddFrameOldCCount

/-! A sole old-C outsider has its own active row group and exactly
two other active groups. The latter two reciprocal normals coincide,
and the entire row of the literal outsider belongs to that line. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace FourRows666

theorem union_two_groups_Z_rank666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (g k:Fin 4) (hz:D.Z.card=1):
    Module.finrank K (activeU T (F.group g∪F.group k∪D.Z))≤5:=by
  classical
  let G:=F.group g∪F.group k
  have h1:=Submodule.finrank_mono (activeU_union_le730 T (F.group g) (F.group k))
  have hs1:=Submodule.finrank_sup_add_finrank_inf_eq (activeU T (F.group g)) (activeU T (F.group k))
  rw [F.group_Urank666,F.group_Urank666] at hs1
  have hG:Module.finrank K (activeU T G)≤4:=by
    change Module.finrank K (activeU T G)≤_ at h1
    omega
  have h2:=Submodule.finrank_mono (activeU_union_le730 T G D.Z)
  have hs2:=Submodule.finrank_sup_add_finrank_inf_eq (activeU T G) (activeU T D.Z)
  have hZ:=activeU_cap_card730 T D.Z
  rw [hz] at hZ
  change Module.finrank K (activeU T (G∪D.Z))≤5
  omega

theorem union_two_groups_Z_card666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (g k:Fin 4) (hgk:g≠k) (hz:D.Z.card=1):
    (F.group g∪F.group k∪D.Z).card=7:=by
  have hd:Disjoint (F.group g∪F.group k) D.Z:=Finset.disjoint_union_left.mpr
    ⟨F.group_disjoint_Z666 g,F.group_disjoint_Z666 k⟩
  have hg3:(F.group g).card=3:=F.groupCard g
  have hk3:(F.group k).card=3:=F.groupCard k
  rw [Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint (F.groups_disjoint666 g k hgk),hg3,hk3,hz]

end FourRows666

set_option maxHeartbeats 800000 in
theorem sole_oldC_no_two_groups666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:StationaryEightData R.T (basisE 2) (Finset.univ\I₀)) (F:FourRows666 D)
    (hZ:D.Z.card=1) (c:Fin 2) (hC:(oddSetsC c\I₀).card≤1)
    (g k:Fin 4) (hgk:g≠k)
    (hg:dotProduct (F.w g) (basisE (oldAxis c))≠0)
    (hk:dotProduct (F.w k) (basisE (oldAxis c))≠0)
    (hOther:∀j,j≠g→j≠k→dotProduct (F.w j) (basisE (oldAxis c))=0):False:=by
  classical
  let a:V:=basisE (oldAxis c)
  let L:=F.group g∪F.group k∪D.Z
  have hL:=F.active_two_groups_Z666 R.exact (oddBasisNZ _) a (oddBasisNZ _) hplane hn hZ g k hgk hg hk hOther
  have hpoint:pointBank a≤activeU R.T L:=by
    change pointBank a≤activeU R.T (F.group g∪F.group k∪D.Z)
    rw [←hL]
    exact pointBank_le_activeU R.exact a (basisE 2) (oddBasisNZ _)
  have hL7:L.card=7:=F.union_two_groups_Z_card666 g k hgk hZ
  have hL5:Module.finrank K (activeU R.T L)≤5:=F.union_two_groups_Z_rank666 g k hZ
  have hLsub:L⊆Finset.univ\I₀:=Finset.union_subset
    (Finset.union_subset (groupLabels_subset _ D.τ _) (groupLabels_subset _ D.τ _)) D.Zsub
  let H:=L∪oddSetsC c
  have hInt:L∩oddSetsC c⊆oddSetsC c\I₀:=by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi).2,(Finset.mem_sdiff.mp (hLsub (Finset.mem_inter.mp hi).1)).2⟩
  have hIc:=Finset.card_le_card hInt
  have hcard:=Finset.card_union_add_card_inter L (oddSetsC c)
  rw [hL7,oddSetsC_card] at hcard
  have hH9:9≤H.card:=by change H.card+(L∩oddSetsC c).card=7+3 at hcard;omega
  have hHcap:=fullpointU_five666 R.exact a (oddBasisNZ _) (activeU R.T L) hpoint hL5 H (by
    intro i hi
    rcases Finset.mem_union.mp hi with hL'|hOld
    · exact activeU_mem R.T L i hL'
    · exact hpoint (R.oldC_U_point666 c i hOld))
  omega

namespace FourRows666

theorem outside_pointrow666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (a v:V) (i:Fin 21) (g j:Fin 4)
    (hi:i∈F.group g) (hj:j≠g) (hU:T.U i=Matrix.vecMulVec a v)
    (hann:dotProduct (F.w j) a≠0):v∈K∙F.b j:=by
  let ii:{i // i∈Finset.univ\I₀}:=⟨i,groupLabels_subset _ D.τ _ hi⟩
  have he:D.τ ii=(F.enum g).val:=(groupLabels_mem_iff _ D.τ _ ii).mp hi
  have hm:=F.outsideLine j ii (fun hh=>hj (F.tags_injective (hh.symm.trans he)))
  change Matrix.vecMul (F.w j) (T.U i)∈K∙F.b j at hm
  rw [hU,Matrix.vecMul_vecMulVec] at hm
  exact (Submodule.smul_mem_iff _ hann).mp hm

end FourRows666

set_option maxHeartbeats 800000 in
theorem sole_C_outsider_repeat666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (hB:∀j,oddSetsB j⊆I₀) (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:StationaryEightData R.T (basisE 2) (Finset.univ\I₀)) (F:FourRows666 D)
    (hZ:D.Z.card=1) (c:Fin 2) (hC:(oddSetsC c\I₀).card≤1)
    (i:Fin 21) (hi:i∈oddSetsC c\I₀) (g:Fin 4) (hg:i∈F.group g):
    ∃j k:Fin 4,j≠g∧k≠g∧j≠k∧
      dotProduct (F.w j) (basisE (oldAxis c))≠0∧dotProduct (F.w k) (basisE (oldAxis c))≠0∧
      F.b j∈K∙F.b k∧R.T.U i∈rowOnlyBank (K∙F.b j):=by
  classical
  let a:V:=basisE (oldAxis c)
  have ha:a≠0:=oddBasisNZ _
  have hUi:=R.oldC_U_point666 c i (Finset.mem_sdiff.mp hi).1
  have hActive:=F.group_own_col_active666 R.exact a g i hg hUi
  have hNext:∃j:Fin 4,j≠g∧dotProduct (F.w j) a≠0:=by
    by_contra! h
    exact F.no_three_common_ann666 R rfl (oddBasisNZ _) hplane hB hZ g a ha h
  obtain ⟨j,hjg,hj⟩:=hNext
  have hNext':∃k:Fin 4,k≠g∧k≠j∧dotProduct (F.w k) a≠0:=by
    by_contra! h
    exact sole_oldC_no_two_groups666 R I₀ hplane hn D F hZ c hC g j hjg.symm hActive hj h
  obtain ⟨k,hkg,hkj,hk⟩:=hNext'
  obtain ⟨v,hv⟩:=pointBank_outer_exists a (R.T.U i) hUi
  have hv0:v≠0:=by
    intro hz
    exact minimal_U_nonzero (exact_minimal21 R.exact (by simp)) i (by rw [hv,hz,Matrix.vecMulVec_zero])
  have hvj:=F.outside_pointrow666 a v i g j hg hjg hv hj
  have hvk:=F.outside_pointrow666 a v i g k hg hkg hv hk
  have hb:=common_nonzero_line v (F.b j) (F.b k) hv0 hvj hvk
  have hrow:R.T.U i∈rowOnlyBank (K∙F.b j):=by
    rw [hv]
    intro p
    exact Submodule.smul_mem _ (a p) hvj
  exact ⟨j,k,hjg,hkg,hkj.symm,hj,hk,hb,hrow⟩

#print axioms FourRows666.union_two_groups_Z_rank666
#print axioms sole_oldC_no_two_groups666
#print axioms FourRows666.outside_pointrow666
#print axioms sole_C_outsider_repeat666
end M3Odd222
