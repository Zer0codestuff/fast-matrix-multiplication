import NativeNineSliceAtom
import TriangleSupportSets
import TriangleSymmetryBase

/-! Add a third independent rank-one C test to the old two C
stations. Its physical row has nonzero last coordinate; the
resulting test family has full row/column aggregates, hence cannot
be supported on nine labels unless the third test is an actual atom. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def thirdStation (s:Vec3 K):Mat3 K:=dyad (![0,0,1]:Vec3 K) s
def threeStationFamily (s:Vec3 K):Submodule K (Mat3 K):=
  Submodule.span K (Set.range (![normalA 0,normalA 1,thirdStation s]:Fin 3→Mat3 K))

theorem standard_axes_span_top (H:Submodule K (Vec3 K))
    (h0:(![1,0,0]:Vec3 K)∈H) (h1:(![0,1,0]:Vec3 K)∈H) (h2:(![0,0,1]:Vec3 K)∈H):H=⊤:=by
  apply top_unique
  intro v hv
  have he:v=v 0 • (![1,0,0]:Vec3 K)+v 1 • (![0,1,0]:Vec3 K)+v 2 • (![0,0,1]:Vec3 K):=by
    funext j;fin_cases j <;>simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
    (Submodule.smul_mem _ _ h2)

theorem threeStationFamily_col_full (s:Vec3 K) (hs:s 2≠0):
    Module.finrank K (colAggregate (threeStationFamily s))=3:=by
  let H:=colAggregate (threeStationFamily s)
  have he0:(![1,0,0]:Vec3 K)∈H:=by
    apply Submodule.subset_span
    refine ⟨normalA 0,Submodule.subset_span ⟨0,rfl⟩,0,?_⟩
    rw [normalA0_matrix]
    funext j;fin_cases j <;>rfl
  have he1:(![0,1,0]:Vec3 K)∈H:=by
    apply Submodule.subset_span
    refine ⟨normalA 1,Submodule.subset_span ⟨1,rfl⟩,1,?_⟩
    rw [normalA1_matrix]
    funext j;fin_cases j <;>rfl
  have hs2:s 2 • (![0,0,1]:Vec3 K)∈H:=by
    apply Submodule.subset_span
    refine ⟨thirdStation s,Submodule.subset_span ⟨2,rfl⟩,2,?_⟩
    funext j;fin_cases j <;>simp [thirdStation,dyad,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  have he2:(![0,0,1]:Vec3 K)∈H:=by
    have he:=Submodule.smul_mem H (s 2)⁻¹ hs2
    rwa [smul_smul,inv_mul_cancel₀ hs,one_smul] at he
  change Module.finrank K H=3
  rw [standard_axes_span_top H he0 he1 he2,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem threeStationFamily_row_full (s:Vec3 K) (hs:s 2≠0):
    Module.finrank K (rowAggregate (threeStationFamily s))=3:=by
  let E:=threeStationFamily s
  let H:=rowAggregate E
  have hrow (C:Mat3 K) (hC:C∈E) (j:Fin 3):C.row j∈H:=by
    apply Submodule.subset_span
    refine ⟨C.transpose,⟨C,hC,rfl⟩,j,rfl⟩
  have hh:(![1,1,0]:Vec3 K)∈H:=by
    have he:=hrow (normalA 0) (Submodule.subset_span ⟨0,rfl⟩) 0
    rwa [normalA0_matrix] at he
  have he1:(![0,1,0]:Vec3 K)∈H:=by
    have he:=hrow (normalA 1) (Submodule.subset_span ⟨1,rfl⟩) 1
    rwa [normalA1_matrix] at he
  have he0:(![1,0,0]:Vec3 K)∈H:=by
    have he:=Submodule.sub_mem H hh he1
    have eq:(![1,1,0]:Vec3 K)-![0,1,0]=(![1,0,0]:Vec3 K):=by funext j;fin_cases j <;>simp
    rwa [eq] at he
  have hsr:s∈H:=by
    have he:=hrow (thirdStation s) (Submodule.subset_span ⟨2,rfl⟩) 2
    have eq:(thirdStation s).row 2=s:=by funext j;simp [thirdStation,dyad,Matrix.vecMulVec_apply,Matrix.row]
    rwa [eq] at he
  have hss:=Submodule.sub_mem H (Submodule.sub_mem H hsr (Submodule.smul_mem H (s 0) he0)) (Submodule.smul_mem H (s 1) he1)
  have eq:s-s 0 • (![1,0,0]:Vec3 K)-s 1 • (![0,1,0]:Vec3 K)=s 2 • (![0,0,1]:Vec3 K):=by
    funext j
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    fin_cases j
    · change s 0-s 0*1-s 1*0=s 2*0;ring
    · change s 1-s 0*0-s 1*1=s 2*0;ring
    · change s 2-s 0*0-s 1*0=s 2*1;ring
  rw [eq] at hss
  have he2:(![0,0,1]:Vec3 K)∈H:=by
    have he:=Submodule.smul_mem H (s 2)⁻¹ hss
    rwa [smul_smul,inv_mul_cancel₀ hs,one_smul] at he
  change Module.finrank K H=3
  rw [standard_axes_span_top H he0 he1 he2,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem thirdStation_support_not_old (s:Vec3 K) (hs:s 2≠0) (G:Finset TriangleSlots)
    (hG:∀i∉G,(D.C.extend D.R).gamma (thirdStation s) i=0)
    (hOld₀:stationSet (Cidx 0)⊆G) (hOld₁:stationSet (Cidx 1)⊆G):9<G.card:=by
  classical
  by_contra hn
  have hE:supported (D.C.extend D.R) G (threeStationFamily s):=by
    intro C hC i hi
    have hker:threeStationFamily s≤(LinearMap.proj i ∘ₗ (D.C.extend D.R).gammaLin).ker:=by
      apply Submodule.span_le.mpr
      rintro M ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      change (D.C.extend D.R).gamma _ i=0
      fin_cases j
      · have ho:i∉stationSet (Cidx 1):=fun h=>hi (hOld₁ h)
        have h00:i∉activeSlice (D.C.extend D.R) (normalC 1):=by rwa [D.C_support 1]
        by_contra hn
        apply h00
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
      · have ho:i∉stationSet (Cidx 0):=fun h=>hi (hOld₀ h)
        have h00:i∉activeSlice (D.C.extend D.R) (normalC 0):=by rwa [D.C_support 0]
        by_contra hn
        apply h00
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
      · exact hG i hi
    exact LinearMap.mem_ker.mp (hker hC)
  have hs0:s≠0:=fun he=>hs (congrFun he _)
  have hAtom:=full_native_nine_rankOne_atom D.exact G (threeStationFamily s) hE (by omega)
    (threeStationFamily_col_full _ hs) (threeStationFamily_row_full _ hs)
    (![0,0,1]:Vec3 K) s (by intro he;have hh:=congrFun he (2:Fin 3);simpa using hh) hs0
    (Submodule.subset_span ⟨2,rfl⟩)
  obtain ⟨j,hj⟩:=D.coverC _ hAtom
  have nonactive (i:Fin 11) (hi:i=0∨i=1):
      (D.C.extend D.R).gamma (thirdStation s) (Sum.inl i)=0:=by
    rcases hi with rfl|rfl <;>
      simp [MatrixTape.gamma,M3Foundation.TwoTriangle.Chart.extend,thirdStation,dyad,Matrix.vecMulVec_apply,
        M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
        M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.hh,Fin.sum_univ_succ]
  classical
  fin_cases j
  · have hm:Sum.inl (1:Fin 11)∈activeSlice (D.C.extend D.R) (thirdStation s):=by
      change Sum.inl (1:Fin 11)∈activeSlice (D.C.extend D.R) (dyad (![0,0,1]:Vec3 K) s)
      rw [hj];decide
    exact (Finset.mem_filter.mp hm).2 (nonactive 1 (Or.inr rfl))
  · have hm:Sum.inl (0:Fin 11)∈activeSlice (D.C.extend D.R) (thirdStation s):=by
      change Sum.inl (0:Fin 11)∈activeSlice (D.C.extend D.R) (dyad (![0,0,1]:Vec3 K) s)
      rw [hj];decide
    exact (Finset.mem_filter.mp hm).2 (nonactive 0 (Or.inl rfl))

end ExactTriangleChart
#print axioms threeStationFamily_col_full
#print axioms threeStationFamily_row_full
#print axioms ExactTriangleChart.thirdStation_support_not_old
end M3TwoTriangle
