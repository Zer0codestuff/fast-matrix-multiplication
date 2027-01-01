import CommonStarBNonzeroShear

/-! Literal native rank bounds for the extracted B* slice. Its
two held banks always contain the full physical native point/row
banks. At least five active labels then require each held span
to have dimension at least four. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
namespace StarBData
variable {D:ExactTriangleChart K} (B:StarBData D)

noncomputable def BactiveU:Submodule K (Mat3 K):=labelSpan (K:=K) (D.C.extend D.R).U B.Bsupport
noncomputable def BactiveW:Submodule K (Mat3 K):=labelSpan (K:=K) (D.C.extend D.R).W B.Bsupport

theorem Bstar_r_ne:B.r≠0:=by
  classical
  intro he
  have hh:=congrFun he (0:Fin 3)
  simpa [B.r0] using hh

theorem Bstar_U_native:rowOnlyBank (P:=Fin 3) (K∙B.r)≤B.BactiveU:=
  rankOne_rowBank_le_activeV D.exact.rotate.rotate _ _ e2_ne_vec

theorem Bstar_W_native:pointBank (Q:=Fin 3) (![0,0,1]:Vec3 K)≤B.BactiveW:=
  pointBank_le_activeU D.exact.rotate.rotate _ _ B.Bstar_r_ne

theorem Bstar_sylvester:
    Module.finrank K B.BactiveU+Module.finrank K B.BactiveW≤B.Bsupport.card+3:=by
  classical
  have hh:=native_slice_sylvester D.exact.rotate.rotate B.Bstar
  change Module.finrank K B.BactiveW+Module.finrank K B.BactiveU≤
    B.Bsupport.card+3*Module.finrank K B.Bstar.mulVecLin.range at hh
  have he:Module.finrank K B.Bstar.mulVecLin.range=1:=by
    change Module.finrank K (Matrix.vecMulVec (![0,0,1]:Vec3 K) B.r).mulVecLin.range=1
    rw [outer_range_eq_point _ _ B.Bstar_r_ne,finrank_span_singleton e2_ne_vec]
  rw [he,mul_one] at hh
  omega

theorem Bstar_W_rank_ge4 (h5:5≤B.Bsupport.card):4≤Module.finrank K B.BactiveW:=by
  classical
  by_contra hn
  have hdim:Module.finrank K B.BactiveW≤3:=by omega
  have hEq:pointBank (Q:=Fin 3) (![0,0,1]:Vec3 K)=B.BactiveW:=by
    apply Submodule.eq_of_le_of_finrank_le B.Bstar_W_native
    rwa [pointBank_finrank _ e2_ne_vec,Fintype.card_fin]
  have hcap:=exact_point_capacity3 D.exact.rotate.rotate (by decide) (![0,0,1]:Vec3 K) e2_ne_vec B.Bsupport
    (fun i hi=>hEq.symm ▸ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩:((D.C.extend D.R).W i)∈B.BactiveW))
  omega

theorem Bstar_U_rank_ge4 (h5:5≤B.Bsupport.card):4≤Module.finrank K B.BactiveU:=by
  classical
  by_contra hn
  have hdim:Module.finrank K B.BactiveU≤3:=by omega
  let R:=rowOnlyBank (P:=Fin 3) (K∙B.r)
  have he:R=B.BactiveU:=by
    apply Submodule.eq_of_le_of_finrank_le B.Bstar_U_native
    rw [rowOnlyBank_finrank,Fintype.card_fin,finrank_span_singleton B.Bstar_r_ne,mul_one]
    exact hdim
  have hcap:=exact_point_capacity3 D.exact.rotate.rotate.reverse.rotate (by decide) B.r B.Bstar_r_ne B.Bsupport
    (fun i hi=>by
      change ((D.C.extend D.R).U i).transpose∈pointBank B.r
      have hh:((D.C.extend D.R).U i)∈R:=he.symm ▸ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩:((D.C.extend D.R).U i)∈B.BactiveU)
      exact hh)
  omega

theorem Bstar_known_mem (i:Fin 11):Sum.inl i∈B.Bsupport↔D.betaKnown B.Bstar i≠0:=by
  classical
  simp only [Bsupport,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

end StarBData
end ExactTriangleChart
#print axioms ExactTriangleChart.StarBData.Bstar_sylvester
#print axioms ExactTriangleChart.StarBData.Bstar_U_rank_ge4
#print axioms ExactTriangleChart.StarBData.Bstar_W_rank_ge4
end M3TwoTriangle
