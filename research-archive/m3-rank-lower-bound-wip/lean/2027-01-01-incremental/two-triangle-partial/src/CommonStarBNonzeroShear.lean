import CommonStarBSupport
import FibreCapacity

/-! Nonzero x1 makes the extracted new B* row exactly h.
The common-row pencil with old B1 is supported on at most
nine labels. Nine active labels violate native physical plane8;
eight saturate the plane and force old C1 into it, contradiction. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter M3SharpPlane
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

 theorem common_row_nine_to_eight {T:TTape} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (H:Submodule K (Vec3 K)) (hH:Module.finrank K H=2) (r:Vec3 K) (hr:r≠0)
    (G:Finset I) (hG:∀a∈H,∀i∉G,T.gamma (dyad a r) i=0) (hcard:G.card≤9):
    ∃L:Finset I,L.card=8∧∀i∈L,T.U i∈columnBank H:=by
  classical
  let E:=laneSection H r
  have hE:supported T G E:=by rintro C ⟨a,ha,rfl⟩ i hi;exact hG a ha i hi
  let L:=supportUnion T G E
  have hs:supported T L E:=supportUnion_supported G E hE
  have hLG:L⊆G:=supportUnion_subset T G E
  have hle:=Finset.card_le_card hLG
  have hL:L.card≤8:=by
    by_contra hn
    have h9:L.card=9:=by omega
    have hproper:∀i∈L,(coeffForm T E i).ker≠⊤:=fun i hi he=>supportUnion_form_nonzero T G E i hi (LinearMap.ker_eq_top.mp he)
    obtain ⟨C,hC⟩:=exists_avoid_finset L (fun i=>(coeffForm T E i).ker) hproper
    have hactive:activeSlice T C.val=L:=by
      ext i
      constructor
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
    have hv:6≤Module.finrank K (activeV T L):=by
      by_contra hn
      have hh:=exact_fullrow_five_capacity h hi r hr (activeV T L) hrow (by omega) L
        (fun i hi=>Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
      omega
    have hu:columnBank (Q:=Fin 3) H≤activeU T L:=by
      have he:=columnBank_le_activeU h L E hs
      rw [laneSection_colAggregate H r hr] at he
      exact he
    have hsy:=native_slice_sylvester h C.val
    rw [hactive,hCa',show dyad a r=Matrix.vecMulVec a r from rfl,outer_range_eq_point a r hr,finrank_span_singleton ha0,Fintype.card_fin,mul_one] at hsy
    have hU6:Module.finrank K (activeU T L)≤6:=by omega
    have he:columnBank (Q:=Fin 3) H=activeU T L:=by
      apply Submodule.eq_of_le_of_finrank_le hu
      rw [columnBank_finrank,Fintype.card_fin,hH]
      exact hU6
    have hcap:=exact_plane_capacity8 h hi H hH L (fun i hi=>he.symm ▸ activeU_mem T L i hi)
    omega
  obtain ⟨h8,hplane⟩:=common_row_eight_physical h hi H hH r hr L (fun a ha i hi=>hs _ ⟨a,ha,rfl⟩ i hi) hL
  exact ⟨L,h8,hplane⟩

namespace ExactTriangleChart
namespace StarBData
variable {D:ExactTriangleChart K} (B:StarBData D)

include B in
theorem starB_nonzero_shear_impossible (hx:D.C.x 1≠0) (hz:D.fwdZeroU.card=3):False:=by
  classical
  let G:=oldKnownSet {0,3,5,6,7,8} D.fwdZeroU
  have hG9:G.card≤9:=by
    change (oldKnownSet {0,3,5,6,7,8} D.fwdZeroU).card≤9
    have hh:=oldKnownSet_card_le ({0,3,5,6,7,8}:Finset (Fin 11)) D.fwdZeroU
    have hc:({0,3,5,6,7,8}:Finset (Fin 11)).card=6:=by decide
    omega
  let H:=rowPlane1 (K:=K)
  let r:Vec3 K:=![1,1,0]
  have hr:r≠0:=by intro he;have hh:=congrFun he (0:Fin 3);simpa [r] using hh
  have hsup:∀a∈H,∀i∉G,(D.C.extend D.R).rotate.rotate.gamma (dyad a r) i=0:=by
    intro a ha i hi
    have he:a 1=0:=(rowPlane1_mem a).mp ha
    have hdecomp:dyad a r=a 0 • normalB 1+a 2 • B.Bstar:=by
      ext j k
      fin_cases j <;>fin_cases k <;>simp [dyad,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        normalB,normalA,triColStd,triRowStd,basisE,flip2,Bstar,B.nonzeroShear hx,r,he]
    rw [hdecomp]
    change (D.C.extend D.R).betaLin (a 0 • normalB 1+a 2 • B.Bstar) i=0
    rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    have h0:(D.C.extend D.R).beta (normalB 1) i=0:=by
      by_contra hn
      have hm:i∈activeSlice (D.C.extend D.R).rotate.rotate (normalB 1):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
      rw [D.B_support 1] at hm
      apply hi
      rcases i with i|i
      · apply (oldKnownSet_inl_iff _ _ _).mpr
        fin_cases i <;>simp [stationSet,Bidx,Fin.exists_fin_succ] at hm ⊢ <;>decide
      · exact False.elim (stationSet_inr _ _ hm)
    have h1:(D.C.extend D.R).beta B.Bstar i=0:=by
      rcases i with i|i
      · exact B.Bstar_known_zero i (fun hm=>hi ((oldKnownSet_inl_iff _ _ _).mpr
          ((by decide : ({3,5,6,7,8}:Finset (Fin 11))⊆{0,3,5,6,7,8}) hm)))
      · exact B.Bstar_supported_zero_top i (fun hm=>hi ((oldKnownSet_inr_iff _ _ _).mpr hm))
    change a 0*(D.C.extend D.R).beta (normalB 1) i+a 2*(D.C.extend D.R).beta B.Bstar i=0
    rw [h0,h1,mul_zero,mul_zero,add_zero]
  obtain ⟨L,hL,hplane⟩:=common_row_nine_to_eight D.exact.rotate.rotate (by decide) H rowPlane1_rank r hr G hsup hG9
  have hrow:∀i∈L,wRow (D.C.extend D.R) (triRowStd 1) i=0:=by
    intro i hi
    have hm:=hplane i hi
    funext j
    have he:((D.C.extend D.R).W i) 1 j=0:=(rowPlane1_mem _).mp (hm j)
    simpa [wRow,triRowStd,Matrix.vecMul,dotProduct,Fin.sum_univ_succ] using he
  have hs0:(activeSlice (D.C.extend D.R) (dyad (triColStd 1) (triRowStd 1))).card=3:=by
    change (activeSlice (D.C.extend D.R) (normalC 0)).card=3
    rw [D.C_support 0];decide
  have hs1:(activeSlice (D.C.extend D.R) (dyad (triColStd 0) (triRowStd 0))).card=3:=by
    change (activeSlice (D.C.extend D.R) (normalC 1)).card=3
    rw [D.C_support 1];decide
  have hdis:Disjoint (activeSlice (D.C.extend D.R) (dyad (triColStd 1) (triRowStd 1)))
      (activeSlice (D.C.extend D.R) (dyad (triColStd 0) (triRowStd 0))):=by
    change Disjoint (activeSlice (D.C.extend D.R) (normalC 0)) (activeSlice (D.C.extend D.R) (normalC 1))
    rw [D.C_support 0,D.C_support 1];decide
  have hinc:=exact_saturated_plane8_no_cross D.exact (by decide) (triColStd 1) (triColStd 0)
    (triRowStd 1) (triRowStd 0) (triCol_ne _) (triCol_ne _) (triRow_ne _) (triRow_ne _) hs0 hs1 hdis L hL hrow
  have h4:Sum.inl (4:Fin 11)∈activeSlice (D.C.extend D.R) (dyad (triColStd 0) (triRowStd 0)):=by
    change Sum.inl (4:Fin 11)∈activeSlice (D.C.extend D.R) (normalC 1)
    rw [D.C_support 1];decide
  have hh:=congrFun (hrow _ (hinc h4)) (0:Fin 3)
  simp [wRow,triRowStd,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,M3Foundation.TwoTriangle.Chart.extend,
    M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e1] at hh

end StarBData
end ExactTriangleChart
#print axioms common_row_nine_to_eight
#print axioms ExactTriangleChart.StarBData.starB_nonzero_shear_impossible
end M3TwoTriangle
