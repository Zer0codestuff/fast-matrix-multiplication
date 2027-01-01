import CommonStarBSupportRanks

/-! Pure-nine U space intersects the extracted native rowbank
in at most one dimension. Three (four) live pure labels therefore
force U span≥5 (≥6). On the W side, two live old solos7/8 have
independent quotient columns modulo the native e2 pointbank,
forcing W span≥5. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem pureNine_row_inter_line (r:Vec3 K) (hr:r 0=1):
    pureNineSpace⊓rowOnlyBank (P:=Fin 3) (K∙r)≤K∙(dyad (![0,0,1]:Vec3 K) r):=by
  classical
  intro M hM
  obtain ⟨s,c,he⟩:=pureNine_form M hM.1
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp (hM.2 1)
  have h0:=congrFun hd (0:Fin 3)
  have h2:=congrFun hd (2:Fin 3)
  have hd0:d=0:=by
    change d*r 0=M 1 0 at h0
    rw [he] at h0
    change d*r 0=(0:K)*s 0+c*((1:K)*0) at h0
    simpa [hr] using h0
  have hc0:c=0:=by
    change d*r 2=M 1 2 at h2
    rw [he] at h2
    change d*r 2=(0:K)*s 2+c*((1:K)*1) at h2
    simpa [hd0] using h2.symm
  rw [hc0,zero_smul,add_zero] at he
  obtain ⟨e,he2⟩:=Submodule.mem_span_singleton.mp (hM.2 2)
  refine Submodule.mem_span_singleton.mpr ⟨e,?_⟩
  have hs:e • r=s:=by
    rw [he] at he2
    funext j
    have hh:=congrFun he2 j
    change e*r j=(1:K)*s j at hh
    simpa only [one_mul,Pi.smul_apply,smul_eq_mul] using hh
  rw [he,←hs]
  ext i j
  change e*((![0,0,1]:Vec3 K) i*r j)=(![0,0,1]:Vec3 K) i*(e*r j)
  ring

theorem pureNine_row_inter_dim (r:Vec3 K) (hr:r 0=1):
    Module.finrank K ↥(pureNineSpace⊓rowOnlyBank (P:=Fin 3) (K∙r))≤1:=by
  classical
  have he:=Submodule.finrank_mono (pureNine_row_inter_line r hr)
  have hn:dyad (![0,0,1]:Vec3 K) r≠0:=by
    intro he
    have hh:=congrFun (congrFun he (2:Fin 3)) (0:Fin 3)
    simp [dyad,Matrix.vecMulVec_apply,hr] at hh
  rwa [finrank_span_singleton hn] at he

namespace ExactTriangleChart
namespace StarBData
variable {D:ExactTriangleChart K} (B:StarBData D)

noncomputable def BpureActive (l:Vec2 K):Finset TriangleSlots:=B.Bsupport∩D.thirdPure l

theorem Bstar_U_pure_rank (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (hsub:D.starOut l⊆D.fwdZeroU):
    (B.BpureActive l).card+2≤Module.finrank K B.BactiveU:=by
  classical
  let J:=B.BpureActive l
  let A:=labelSpan (K:=K) (D.C.extend D.R).U J
  let R:=rowOnlyBank (P:=Fin 3) (K∙B.r)
  have hJ:J⊆D.thirdPure l:=Finset.inter_subset_right
  have hJ':J⊆B.Bsupport:=Finset.inter_subset_left
  have hli:=D.pureNine_independent l hc hd h3 hsub
  have hA:=span_basis_subset (D.C.extend D.R).U (D.thirdPure l) J hJ hli
  change Module.finrank K A=J.card at hA
  have hAplane:A≤pureNineSpace:=by
    rw [←D.pureNine_span l hc hd h3 hsub]
    apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    exact Submodule.subset_span ⟨⟨i.val,hJ i.property⟩,rfl⟩
  have hAactive:A≤B.BactiveU:=by
    apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    exact Submodule.subset_span ⟨⟨i.val,hJ' i.property⟩,rfl⟩
  have hinf:Module.finrank K ↥(A⊓R)≤1:=
    (Submodule.finrank_mono (inf_le_inf hAplane le_rfl)).trans (pureNine_row_inter_dim B.r B.r0)
  have hR:Module.finrank K R=3:=by rw [rowOnlyBank_finrank,Fintype.card_fin,finrank_span_singleton B.Bstar_r_ne,mul_one]
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq A R
  rw [hA,hR] at hh
  have hsup:=Submodule.finrank_mono (sup_le hAactive B.Bstar_U_native)
  change Module.finrank K ↥(A⊔R)≤Module.finrank K B.BactiveU at hsup
  change J.card+2≤Module.finrank K B.BactiveU
  omega

theorem Bstar_W_two_solos_rank (h7:Sum.inl (7:Fin 11)∈B.Bsupport) (h8:Sum.inl (8:Fin 11)∈B.Bsupport):
    5≤Module.finrank K B.BactiveW:=by
  classical
  let v:Fin 2→Mat3 K:=![D.C.W 8,D.C.W 7]
  let S:=Submodule.span K (Set.range v)
  let A:=pointBank (Q:=Fin 3) (![0,0,1]:Vec3 K)
  have hli:LinearIndependent K v:=by
    apply Fintype.linearIndependent_iff.mpr
    intro z hz
    have h0:=congrFun (congrFun hz (0:Fin 3)) (2:Fin 3)
    have h1:=congrFun (congrFun hz (1:Fin 3)) (2:Fin 3)
    simp [v,Fin.sum_univ_succ,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,M3Foundation.TwoTriangle.Chart.W,
      M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,
      dyad,Matrix.vecMulVec_apply] at h0 h1
    intro i;fin_cases i <;>assumption
  have hS:Module.finrank K S=2:=by rw [finrank_span_eq_card hli,Fintype.card_fin]
  have hSA:S≤B.BactiveW:=by
    apply Submodule.span_le.mpr
    rintro M ⟨j,rfl⟩
    fin_cases j
    · exact Submodule.subset_span ⟨⟨Sum.inl 8,h8⟩,rfl⟩
    · exact Submodule.subset_span ⟨⟨Sum.inl 7,h7⟩,rfl⟩
  have hdis:Disjoint A S:=by
    apply disjoint_iff.mpr
    apply bot_unique
    intro M hM
    have hs: M∈(bankMap (K:=K) v).range:=by rw [bankMap_range];exact hM.2
    obtain ⟨z,hz⟩:=hs
    obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp (hM.1 2)
    have h0:=congrFun hd (0:Fin 3)
    have h1:=congrFun hd (1:Fin 3)
    rw [←hz] at h0 h1
    simp [v,bankMap,Fin.sum_univ_succ,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,M3Foundation.TwoTriangle.Chart.W,
      M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,
      dyad,Matrix.vecMulVec_apply,Pi.smul_apply] at h0 h1
    have hz0:z=0:=by
      funext j;fin_cases j
      · exact h0.symm
      · exact h1.symm
    rw [←hz,hz0,map_zero]
    exact Submodule.zero_mem _
  have hA:Module.finrank K A=3:=by rw [pointBank_finrank _ e2_ne_vec,Fintype.card_fin]
  have hmass:=Submodule.finrank_sup_add_finrank_inf_eq A S
  rw [disjoint_iff.mp hdis,finrank_bot,add_zero,hA,hS] at hmass
  have hh:=Submodule.finrank_mono (sup_le B.Bstar_W_native hSA)
  change Module.finrank K ↥(A⊔S)≤Module.finrank K B.BactiveW at hh
  omega

end StarBData
end ExactTriangleChart
#print axioms pureNine_row_inter_dim
#print axioms ExactTriangleChart.StarBData.Bstar_U_pure_rank
#print axioms ExactTriangleChart.StarBData.Bstar_W_two_solos_rank
end M3TwoTriangle
