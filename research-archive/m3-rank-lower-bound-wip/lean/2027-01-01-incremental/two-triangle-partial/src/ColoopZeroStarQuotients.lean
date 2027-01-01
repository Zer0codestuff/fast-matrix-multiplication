import ColoopZeroStarSupport

/-! Fixed quotient pivot pair W0,W5, then the untouched native
rowbank plus the fixed U9,U10 quotient pair. Both independence
arguments are literal coordinate probes and are characteristic-free. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar

def zeroStarPoint:Submodule K (Mat3 K):=pointBank (Q:=Fin 3) (![0,1,0]:Vec3 K)
def zeroStarDelete:Finset TriangleSlots:={Sum.inl 0,Sum.inl 5}

theorem zeroStarPoint_rows (M:Mat3 K) (hm:M∈(zeroStarPoint:Submodule K (Mat3 K))) (q:Fin 3):M 0 q=0∧M 2 q=0:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hm q)
  exact ⟨by simpa [Matrix.col,Pi.smul_apply] using (congrFun hc (0:Fin 3)).symm,
    by simpa [Matrix.col,Pi.smul_apply] using (congrFun hc (2:Fin 3)).symm⟩

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem zeroStar_W0_quot_ne:zeroStarPoint.mkQ (D.C.W 0)≠0:=by
  intro he
  have hm:D.C.W 0∈(zeroStarPoint:Submodule K (Mat3 K)):=(Submodule.Quotient.mk_eq_zero _).mp he
  have hh: D.C.W 0 0 0=0:=(zeroStarPoint_rows _ hm 0).1
  simpa [M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.hh] using hh

theorem zeroStar_W5_not_quot_line (c:K):c • zeroStarPoint.mkQ (D.C.W 0)≠zeroStarPoint.mkQ (D.C.W 5):=by
  intro he
  have hzero:zeroStarPoint.mkQ (D.C.W 5-c • D.C.W 0)=0:=by rw [map_sub,map_smul,he,sub_self]
  have hm:D.C.W 5-c • D.C.W 0∈(zeroStarPoint:Submodule K (Mat3 K)):=(Submodule.Quotient.mk_eq_zero _).mp hzero
  have hh:= (zeroStarPoint_rows _ hm 0).2
  simpa [M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] using hh

theorem zeroStar_delete_indep:
    LinearIndependent K (fun j:{j//j∈zeroStarDelete}=>zeroStarPoint.mkQ ((D.C.extend D.R).W j.val)):=by
  classical
  let v:TriangleSlots→Mat3 K ⧸ zeroStarPoint:=fun j=>zeroStarPoint.mkQ ((D.C.extend D.R).W j)
  have hli:= (linearIndepOn_pair_iff (K:=K) v (by decide:Sum.inl (0:Fin 11)≠(Sum.inl (5:Fin 11):TriangleSlots)) D.zeroStar_W0_quot_ne).mpr D.zeroStar_W5_not_quot_line
  change LinearIndepOn K v (zeroStarDelete:Set TriangleSlots)
  simpa [zeroStarDelete] using hli

namespace VColoopData
variable {D} {i:Fin 10} (P:D.VColoopData i)

def zeroStarRowBank:Submodule K (Mat3 K):=rowOnlyBank (P:=Fin 3) P.zeroStarPlane

theorem zeroStarPlane_mem_e1:(![0,1,0]:Vec3 K)∈P.zeroStarPlane:=Submodule.subset_span (by simp [zeroStarPlane])

theorem zeroStar_U9_quot_ne (hr:P.zeroStarRow 0≠0):P.zeroStarRowBank.mkQ (D.C.U 9)≠0:=by
  intro he
  have hm:D.C.U 9∈P.zeroStarRowBank:=(Submodule.Quotient.mk_eq_zero _).mp he
  have hh:(D.C.U 9).row 1∈P.zeroStarPlane:=hm 1
  have he':(D.C.U 9).row 1=(![0,0,1]:Vec3 K):=by
    funext q;fin_cases q <;>simp [Matrix.row,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2]
  rw [he'] at hh
  exact P.zeroStarPlane_no_e2 hr hh

theorem zeroStar_U10_not_quot_line (hr:P.zeroStarRow 0≠0) (c:K):
    c • P.zeroStarRowBank.mkQ (D.C.U 9)≠P.zeroStarRowBank.mkQ (D.C.U 10):=by
  intro he
  have hzero:P.zeroStarRowBank.mkQ (D.C.U 10-c • D.C.U 9)=0:=by rw [map_sub,map_smul,he,sub_self]
  have hm:D.C.U 10-c • D.C.U 9∈P.zeroStarRowBank:=(Submodule.Quotient.mk_eq_zero _).mp hzero
  have hh:(D.C.U 10-c • D.C.U 9).row 0∈P.zeroStarPlane:=hm 0
  have he':(D.C.U 10-c • D.C.U 9).row 0=(![0,0,1]:Vec3 K)-D.C.x 5 • (![0,1,0]:Vec3 K):=by
    funext q;fin_cases q <;>simp [Matrix.row,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,Matrix.sub_apply,Matrix.smul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [he'] at hh
  have hplus:=Submodule.add_mem P.zeroStarPlane hh (Submodule.smul_mem P.zeroStarPlane (D.C.x 5) P.zeroStarPlane_mem_e1)
  rw [sub_add_cancel] at hplus
  exact P.zeroStarPlane_no_e2 hr hplus

theorem zeroStar_surplus_ge2 (hr:P.zeroStarRow 0≠0):
    2≤Module.finrank K (labelSpan (K:=K) (fun j=>P.zeroStarRowBank.mkQ ((D.C.extend D.R).U j)) (P.zeroStarG9\zeroStarDelete)):=by
  classical
  let v:Fin 2→Mat3 K ⧸ P.zeroStarRowBank:=![P.zeroStarRowBank.mkQ (D.C.U 9),P.zeroStarRowBank.mkQ (D.C.U 10)]
  have hli:LinearIndependent K v:=(LinearIndependent.pair_iff' (P.zeroStar_U9_quot_ne hr)).mpr (P.zeroStar_U10_not_quot_line hr)
  have hsub:Submodule.span K (Set.range v)≤labelSpan (K:=K) (fun j=>P.zeroStarRowBank.mkQ ((D.C.extend D.R).U j)) (P.zeroStarG9\zeroStarDelete):=by
    apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    fin_cases j
    · exact Submodule.subset_span ⟨⟨Sum.inl 9,by simp [zeroStarG9,zeroStarDelete,oldKnownSet_inl_iff]⟩,rfl⟩
    · exact Submodule.subset_span ⟨⟨Sum.inl 10,by simp [zeroStarG9,zeroStarDelete,oldKnownSet_inl_iff]⟩,rfl⟩
  have h:=Submodule.finrank_mono hsub
  rwa [finrank_span_eq_card hli,Fintype.card_fin] at h

theorem zeroStarG9_delete_card_le: (P.zeroStarG9\zeroStarDelete).card≤7:=by
  classical
  have hsub:zeroStarDelete⊆P.zeroStarG9:=by
    intro j hj
    have he:j=Sum.inl (0:Fin 11)∨j=Sum.inl (5:Fin 11):=by simpa [zeroStarDelete] using hj
    rcases he with rfl|rfl <;>simp [zeroStarG9,oldKnownSet_inl_iff]
  have hc:=oldKnownSet_card_le ({0,1,2,4,5,7,9,10}:Finset (Fin 11)) ({i}:Finset (Fin 10))
  change P.zeroStarG9.card≤_ at hc
  norm_num at hc
  rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hsub]
  have he:zeroStarDelete.card=2:=by decide
  omega

include P in
theorem zeroStar_impossible (hz:maskEval TPlus (D.R.W i)=0):False:=by
  have hr:=P.zeroStarRow0_ne hz
  have h2:=P.zeroStar_surplus_ge2 hr
  have hb:=point_projected_native_budget D.exact.rotate.rotate P.zeroStarG9 zeroStarDelete (![0,1,0]:Vec3 K) e1_ne_vec P.zeroStarPlane
    (P.zeroStarG9_supported hz) D.zeroStar_delete_indep
  change Module.finrank K (labelSpan (K:=K) (fun j=>P.zeroStarRowBank.mkQ ((D.C.extend D.R).U j)) (P.zeroStarG9\zeroStarDelete))+3*Module.finrank K P.zeroStarPlane≤_ at hb
  rw [P.zeroStarPlane_rank hz] at hb
  have hc:=P.zeroStarG9_delete_card_le
  omega

end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.zeroStar_delete_indep
#print axioms ExactTriangleChart.VColoopData.zeroStar_surplus_ge2
#print axioms ExactTriangleChart.VColoopData.zeroStar_impossible
end M3TwoTriangle
