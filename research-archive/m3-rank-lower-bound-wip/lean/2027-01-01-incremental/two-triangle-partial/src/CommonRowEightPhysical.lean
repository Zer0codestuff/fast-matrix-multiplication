import CommonStarZ4Dim
import RankOneSupportSix

/-! Native common-row 2-plane support saturation: any support of
size ≤8 is exactly eight, and every literal first factor lies in
the native physical column plane. Uses the sharp fullpoint4 cap5
in addition to the already-certified weak thin-seven argument. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter M3SharpPlane
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem common_row_eight_physical {T:TTape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (H:Submodule K (Vec3 K)) (hH:Module.finrank K H=2) (r:Vec3 K) (hr:r≠0)
    (G:Finset I) (hG:∀a∈H,∀i∉G,T.gamma (dyad a r) i=0) (hcard:G.card≤8):
    G.card=8∧∀i∈G,T.U i∈columnBank H:=by
  classical
  let E:=laneSection H r
  have hE:supported T G E:=by rintro C ⟨a,ha,rfl⟩ i hi;exact hG a ha i hi
  let L:=supportUnion T G E
  have hs:supported T L E:=supportUnion_supported G E hE
  have hLG:L⊆G:=supportUnion_subset T G E
  have hLmin:=common_row_plane_support_eight h (by decide) (exact_point_capacity3 h.reverse.rotate hI)
    (exact_weak_fullrow_four h hI) H hH r hr L (fun a ha i hi=>hs _ ⟨a,ha,rfl⟩ i hi)
  have hle:=Finset.card_le_card hLG
  have h8:L.card=8:=by omega
  have hG8:G.card=8:=by omega
  have hLG':L=G:=Finset.eq_of_subset_of_card_le hLG (by omega)
  have hproper:∀i∈L,(coeffForm T E i).ker≠⊤:=fun i hi he=>supportUnion_form_nonzero T G E i hi (LinearMap.ker_eq_top.mp he)
  obtain ⟨C,hC⟩:=exists_avoid_finset L (fun i=>(coeffForm T E i).ker) hproper
  have hactive:activeSlice T C.val=L:=by
    ext i;constructor
    · intro hi;by_contra hn;exact (Finset.mem_filter.mp hi).2 (hs C.val C.property i hn)
    · intro hi;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he=>hC i hi (LinearMap.mem_ker.mpr he)⟩
  obtain ⟨a,ha,hCa⟩:=C.property
  have hCa':C.val=dyad a r:=hCa.symm
  have ha0:a≠0:=by
    intro he
    obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0<L.card)
    apply hC i hi
    apply LinearMap.mem_ker.mpr
    change T.gamma C.val i=0
    rw [hCa',he]
    simp [dyad,MatrixTape.gamma]
  have hrow:rowOnlyBank (P:=Fin 3) (K∙r)≤activeV T L:=by
    rw [←hactive,hCa']
    exact rankOne_rowBank_le_activeV h a r ha0
  have hV5:5≤Module.finrank K (activeV T L):=by
    by_contra hn
    have hV4:Module.finrank K (activeV T L)≤4:=by omega
    have hcap:=exact_fullrow_four_capacity h hI r hr (activeV T L) hrow hV4 L (fun i hi=>Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    omega
  have hUle:columnBank (Q:=Fin 3) H≤activeU T L:=by
    have he:=columnBank_le_activeU h L E hs
    rw [laneSection_colAggregate H r hr] at he
    exact he
  have hsy:=native_slice_sylvester h C.val
  rw [hactive,hCa',show dyad a r=Matrix.vecMulVec a r from rfl,outer_range_eq_point a r hr,finrank_span_singleton ha0,Fintype.card_fin,mul_one] at hsy
  have hU6:Module.finrank K (activeU T L)≤6:=by omega
  have he:columnBank (Q:=Fin 3) H=activeU T L:=by
    apply Submodule.eq_of_le_of_finrank_le hUle
    rw [columnBank_finrank,Fintype.card_fin,hH]
    exact hU6
  refine ⟨hG8,?_⟩
  intro i hi
  rw [he]
  exact activeU_mem T L i (hLG'.symm ▸ hi)

#print axioms common_row_eight_physical
end M3TwoTriangle
