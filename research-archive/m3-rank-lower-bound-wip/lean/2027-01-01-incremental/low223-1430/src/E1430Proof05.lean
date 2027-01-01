import E1430Proof05B
import PlaneSixPartition730
import PlaneSixCode730


/- Exact body of AInvariantSix1430.lean; imports hoisted. -/
/-! Exact-six invariant alternative: the high seven-label ray can
meet only one five-label group and one uncovered C0 label. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Low627 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem C0_two_rays_separate1430 (R:Raw1430 K) (F:HeldFrames1430 R)
    (v:Fin 3→K)
    (h3:wRow (SA1430 R) (R.A.row 0) 3∈K∙v)
    (h9:wRow (SA1430 R) (R.A.row 0) 9∈K∙v):False:=by
  have hNZ:=SA_C0_outside_plane1430 R F
  have h3e:=wRow_outer1430 (T:=SA1430 R) (R.A.row 0) (R.C.col 0) (F.C0.b 1) 3 (F.C0.hU 1)
  have h9e:=wRow_outer1430 (T:=SA1430 R) (R.A.row 0) (R.C.col 0) (F.C0.b 2) 9 (F.C0.hU 2)
  have hδ:dotProduct (R.A.row 0) (R.C.col 0)≠0:=by
    intro hz;exact hNZ.1 (by rw [h3e,hz,zero_smul])
  rw [h3e] at h3;rw [h9e] at h9
  have h3':F.C0.b 1∈K∙v:=(Submodule.smul_mem_iff _ hδ).mp h3
  have h9':F.C0.b 2∈K∙v:=(Submodule.smul_mem_iff _ hδ).mp h9
  have hv:v∈K∙F.C0.b 2:=same_span_symm1430 _ _ (F.C0.bNZ 2) h9'
  exact pair_not_parallel1430 F.C0.b F.C0.bLI (by decide: (1:Fin 3)≠2)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv h3')

theorem A_high_ray_impossible1430 (R:Raw1430 K) (F:HeldFrames1430 R)
    (E:EightSplit1430 (SB1430 R) (R.B.col 0) IB8_1430 B0set1430)
    (H:Finset (Fin 21)) (v:Fin 3→K) (hv:v≠0)
    (h7:H.card=7) (hsub:H⊆Finset.univ\IA6_1430) (hdis:Disjoint H A0set1430)
    (hn:∀i∈H,wRow (SA1430 R) (R.A.row 0) i≠0)
    (hrow:∀i∈H,wRow (SA1430 R) (R.A.row 0) i∈K∙v):False:=by
  classical
  have hpart:E.G 0∪E.G 1=CoreJ1430:=E.partition.trans (by decide)
  have hsub':H⊆CoreJ1430∪({3,9}:Finset (Fin 21)):=by
    intro i hi
    exact (by decide:((Finset.univ\IA6_1430)\A0set1430)⊆CoreJ1430∪({3,9}:Finset (Fin 21)))
      (Finset.mem_sdiff.mpr ⟨hsub hi,fun he=>Finset.disjoint_left.mp hdis hi he⟩)
  have hOne:Disjoint H (E.G 0)∨Disjoint H (E.G 1):=by
    by_contra! h
    obtain ⟨i,hi,hiG⟩:=Finset.not_disjoint_iff.mp h.1
    obtain ⟨j,hj,hjG⟩:=Finset.not_disjoint_iff.mp h.2
    exact split_ray_separated1430 R F E v hv i j hiG hjG (hn i hi) (hn j hj) (hrow i hi) (hrow j hj)
  have htwo: (3:Fin 21)∉H∨(9:Fin 21)∉H:=by
    by_contra! h
    exact C0_two_rays_separate1430 R F v (hrow 3 h.1) (hrow 9 h.2)
  have hsmall:(H∩({3,9}:Finset (Fin 21))).card≤1:=by
    rcases htwo with h|h
    · have hsub:H∩({3,9}:Finset (Fin 21))⊆{9}:=by
        intro i hi
        obtain ⟨hi,hj⟩:=Finset.mem_inter.mp hi
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact False.elim (h hi)
        · exact hj
      simpa using Finset.card_le_card hsub
    · have hs:H∩({3,9}:Finset (Fin 21))⊆{3}:=by
        intro i hi
        obtain ⟨hi,hj⟩:=Finset.mem_inter.mp hi
        rcases Finset.mem_insert.mp hj with rfl|hj
        · simp
        · have e:=Finset.mem_singleton.mp hj
          exact False.elim (h (e▸hi))
      simpa using Finset.card_le_card hs
  obtain ⟨j,hg⟩:∃j:Fin 2,H⊆E.G j∪(H∩({3,9}:Finset (Fin 21))):=by
    rcases hOne with h|h
    · refine ⟨1,?_⟩
      intro i hi
      have hh:=hsub' hi
      rw [←hpart] at hh
      rcases Finset.mem_union.mp hh with hh|hh
      · rcases Finset.mem_union.mp hh with hh|hh
        · exact False.elim (Finset.disjoint_left.mp h hi hh)
        · exact Finset.mem_union_left _ hh
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi,hh⟩)
    · refine ⟨0,?_⟩
      intro i hi
      have hh:=hsub' hi
      rw [←hpart] at hh
      rcases Finset.mem_union.mp hh with hh|hh
      · rcases Finset.mem_union.mp hh with hh|hh
        · exact Finset.mem_union_left _ hh
        · exact False.elim (Finset.disjoint_left.mp h hi hh)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi,hh⟩)
  have hc:=Finset.card_le_card hg
  have hu:=Finset.card_union_le (E.G j) (H∩({3,9}:Finset (Fin 21)))
  rw [h7] at hc;rw [E.card5 j] at hu
  omega

#print axioms C0_two_rays_separate1430
#print axioms A_high_ray_impossible1430
end M3Low1430
