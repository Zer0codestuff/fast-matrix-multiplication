import CommonTopExteriorProjection

/-! Ten-label common-top branch: exact quotient rank three, no
literal quotient coloops, and distinct exterior column directions
force the complementary primal span to drop. The native one-pivot
projection budget gives the pair guard. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

abbrev TopSupportType := {i:TriangleSlots // i∈D.commonTopSupport}
noncomputable def UquotOnSupport:D.TopSupportType→Fin 6→K:=fun i=>topTwoRows ((D.C.extend D.R).U i.val)
noncomputable def VcolOnSupport:D.TopSupportType→Vec3 K:=fun i=>colOne ((D.C.extend D.R).V i.val)
noncomputable def nonzeroExterior:Finset D.TopSupportType:=by
  classical
  exact Finset.univ.filter fun i=>D.VcolOnSupport i≠0

theorem commonTop_card_type (hc:D.commonTopSupport.card=10):Fintype.card D.TopSupportType=10:=by
  classical
  rwa [Fintype.card_coe]

theorem UquotOnSupport_rank (hr:Module.finrank K D.UquotSpan=3):
    Module.finrank K (Submodule.span K (Set.range D.UquotOnSupport))=3:=hr

theorem UquotOnSupport_no_coloop (hr:Module.finrank K D.UquotSpan=3) (hc:D.commonTopSupport.card=10)
    (i:D.TopSupportType):coeffEval (K:=K) D.UquotOnSupport i≠0:=by
  classical
  intro he
  have hd:=labelSpan_erase_rank_drop (K:=K) (fun j=>topTwoRows ((D.C.extend D.R).U j)) D.commonTopSupport i he
  change Module.finrank K (labelSpan (K:=K) (fun j=>topTwoRows ((D.C.extend D.R).U j)) (D.commonTopSupport.erase i.val))<Module.finrank K D.UquotSpan at hd
  have hr':Module.finrank K (labelSpan (K:=K) (fun j=>topTwoRows ((D.C.extend D.R).U j)) (D.commonTopSupport.erase i.val))≤2:=by omega
  have hb:=topTwoRows_small_cap D.exact (by decide) (D.commonTopSupport.erase i.val) hr'
  rw [Finset.card_erase_of_mem i.property,hc] at hb
  omega

theorem nonzeroExterior_map:
    D.nonzeroExterior.map (slotEmbedding D.commonTopSupport)=outsideV (D.C.extend D.R) rowPlane1 D.commonTopSupport:=by
  classical
  ext i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have he:colOne ((D.C.extend D.R).V j.val)≠0:=(Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨j.property,?_⟩
    intro hm;apply he;apply LinearMap.mem_ker.mp;rwa [colOne_ker]
  · intro hi
    obtain ⟨hiG,hn⟩:=Finset.mem_filter.mp hi
    refine ⟨⟨i,hiG⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    intro hz;apply hn;rw [←colOne_ker];exact LinearMap.mem_ker.mpr hz

theorem nonzeroExterior_card_ge_four (hc:D.commonTopSupport.card=10):4≤D.nonzeroExterior.card:=by
  classical
  have hm:=rowPlane_outside_mass (D.C.extend D.R) D.exact (by decide) rowPlane1 rowPlane1_rank D.commonTopSupport oldVPlanePair
    D.oldVPlanePair_disjoint D.oldVPlanePair_mem
  rw [←D.nonzeroExterior_map,Finset.card_map,hc] at hm
  have h2:oldVPlanePair.card=2:=by decide
  omega

theorem Uquot_pair_nonprop_drop (hc:D.commonTopSupport.card=10) (hr:Module.finrank K D.UquotSpan=3)
    (i j:D.TopSupportType) (hi:i∈D.nonzeroExterior) (hj:j∈D.nonzeroExterior) (hn:D.VcolOnSupport i∉K∙D.VcolOnSupport j):
    Module.finrank K (complementSpan (K:=K) D.UquotOnSupport {i,j})<Module.finrank K (Submodule.span K (Set.range D.UquotOnSupport)):=by
  classical
  let S:=((Finset.univ:Finset D.TopSupportType)\{i,j}).map (slotEmbedding D.commonTopSupport)
  let u:TriangleSlots→Fin 6→K:=fun i=>topTwoRows ((D.C.extend D.R).U i)
  have he:labelSpan (K:=K) u S=complementSpan (K:=K) D.UquotOnSupport {i,j}:=labelSpan_slot_map _ _ _
  have hS:S⊆D.commonTopSupport:=slot_map_sub _ _
  have hle:labelSpan (K:=K) u S≤D.UquotSpan:=by
    apply Submodule.span_le.mpr
    rintro z ⟨k,rfl⟩;exact Submodule.subset_span ⟨⟨k.val,hS k.property⟩,rfl⟩
  have hdim:=Submodule.finrank_mono hle
  have hu:=D.UquotOnSupport_rank hr
  by_contra hb
  have h3:Module.finrank K (labelSpan (K:=K) u S)=3:=by rw [←he] at hb;omega
  obtain ⟨Z,hZ,hli,hspan⟩:=M3NoConic.literal_basis_subset (K:=K) u S
  have hZ3:Z.card=3:=by rw [literal_basis_card (K:=K) u S Z ⟨hZ,hli,hspan⟩,h3]
  have hZG:Z⊆D.commonTopSupport:=hZ.trans hS
  have hiZ:i.val∉Z:=by
    intro him
    obtain ⟨k,hk,hEq⟩:=Finset.mem_map.mp (hZ him)
    have hk':k=i:=Subtype.ext hEq
    exact (Finset.mem_sdiff.mp hk).2 (by simp [hk'])
  have hjZ:j.val∉Z:=by
    intro hjm
    obtain ⟨k,hk,hEq⟩:=Finset.mem_map.mp (hZ hjm)
    have hk':k=j:=Subtype.ext hEq
    exact (Finset.mem_sdiff.mp hk).2 (by simp [hk'])
  have hbnd:=D.commonTop_col_survivor_budget Z hli
  rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hZG,hc,hZ3] at hbnd
  let H:=labelSpan (K:=K) (fun l=>colOne ((D.C.extend D.R).V l)) (D.commonTopSupport\Z)
  have hH:Module.finrank K H≤1:=by
    change Module.finrank K H+6≤_ at hbnd
    omega
  have hiH:D.VcolOnSupport i∈H:=Submodule.subset_span ⟨⟨i.val,Finset.mem_sdiff.mpr ⟨i.property,hiZ⟩⟩,rfl⟩
  have hjH:D.VcolOnSupport j∈H:=Submodule.subset_span ⟨⟨j.val,Finset.mem_sdiff.mpr ⟨j.property,hjZ⟩⟩,rfl⟩
  have hjNZ:D.VcolOnSupport j≠0:=(Finset.mem_filter.mp hj).2
  have hline:K∙D.VcolOnSupport j=H:=by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hjH)
    rw [finrank_span_singleton hjNZ]
    exact hH
  exact hn (hline.symm ▸ hiH)

end ExactTriangleChart
#print axioms ExactTriangleChart.UquotOnSupport_no_coloop
#print axioms ExactTriangleChart.nonzeroExterior_card_ge_four
#print axioms ExactTriangleChart.Uquot_pair_nonprop_drop
end M3TwoTriangle
