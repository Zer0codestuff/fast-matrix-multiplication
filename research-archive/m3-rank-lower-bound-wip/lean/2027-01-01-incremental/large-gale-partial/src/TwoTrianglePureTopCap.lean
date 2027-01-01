import TriangleSupportSets
import VGroupBothPureSupport
import FullPointSixCapacity

/-! Pure-second top mask literal capacity. The transposed physical
space has three prescribed zero entries, dimension at most six and
contains the entire row-point bank of e2. Five explicitly known
factors already occupy it, leaving at most five residual labels.
No arbitrary six-dimensional capacity is asserted. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter M3Integration
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def pureTopTEmbed:(Fin 6→K)→ₗ[K]Mat3 K where
  toFun z:=!![0,0,z 0;z 1,0,z 2;z 3,z 4,z 5]
  map_add' x y:=by ext i j;fin_cases i <;>fin_cases j <;>simp [Matrix.add_apply,Pi.add_apply]
  map_smul' t x:=by ext i j;fin_cases i <;>fin_cases j <;>simp [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]

def pureTopTSpace:Submodule K (Mat3 K):=pureTopTEmbed.range

theorem pureTopTSpace_dim:Module.finrank K (pureTopTSpace (K:=K))≤6:=by
  have h:=LinearMap.finrank_range_le (pureTopTEmbed (K:=K))
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  change Module.finrank K ↥(pureTopTEmbed (K:=K)).range≤6
  exact h

theorem pureTopTSpace_of_zeros (M:Mat3 K) (h00:M 0 0=0) (h01:M 0 1=0) (h11:M 1 1=0):M∈pureTopTSpace:=by
  refine ⟨![M 0 2,M 1 0,M 1 2,M 2 0,M 2 1,M 2 2],?_⟩
  ext i j;fin_cases i <;>fin_cases j <;>simp [pureTopTEmbed,h00,h01,h11]

theorem pureTopTSpace_fullrow:rowOnlyBank (P:=Fin 3) (K∙(![0,0,1]:Vec3 K))≤pureTopTSpace:=by
  intro M hM
  have hm₀:=hM (0:Fin 3)
  have hm₁:=hM (1:Fin 3)
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hm₀
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hm₁
  have h00:M 0 0=0:=by simpa [Matrix.row,Pi.smul_apply] using (congrFun ha (0:Fin 3)).symm
  have h01:M 0 1=0:=by simpa [Matrix.row,Pi.smul_apply] using (congrFun ha (1:Fin 3)).symm
  have h11:M 1 1=0:=by simpa [Matrix.row,Pi.smul_apply] using (congrFun hb (1:Fin 3)).symm
  exact pureTopTSpace_of_zeros M h00 h01 h11

-- A generic family of five known and J unknown transposed factors.
theorem pureTop_count_le_five
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) TriangleSlots) (h:T.BrentExact)
    (G:Finset (Fin 11)) (hG:G.card=5) (J:Finset (Fin 10))
    (hknown:∀i∈G,T.V (Sum.inl i)∈pureTopTSpace)
    (hunknown:∀i∈J,T.V (Sum.inr i)∈pureTopTSpace):J.card≤5:=by
  classical
  let L:=oldKnownSet G J
  have hL:L.card=G.card+J.card:=by
    change (G.image (Sum.inl:Fin 11→TriangleSlots)∪J.image (Sum.inr:Fin 10→TriangleSlots)).card=_
    have hd:Disjoint (G.image (Sum.inl:Fin 11→TriangleSlots)) (J.image (Sum.inr:Fin 10→TriangleSlots)):=by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
      obtain ⟨q,hq,hEq⟩:=Finset.mem_image.mp hj
      contradiction
    rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hmem:∀i∈L,T.V i∈pureTopTSpace:=by
    intro i hi
    rcases i with i|i
    · exact hknown i ((oldKnownSet_inl_iff G J i).mp hi)
    · exact hunknown i ((oldKnownSet_inr_iff G J i).mp hi)
  have he2:(![0,0,1]:Vec3 K)≠0:=by intro he;have hh:=congrFun he (2:Fin 3);simpa using hh
  have hcap:=exact_fullrow_six_capacity T h (by decide) (![0,0,1]:Vec3 K) he2
    pureTopTSpace pureTopTSpace_fullrow pureTopTSpace_dim L hmem
  omega

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def knownPureU:Finset (Fin 11):={4,7,8,9,10}
def knownPureW:Finset (Fin 11):={3,5,6,7,8}

theorem known_U_pure (i:Fin 11) (hi:i∈knownPureU):(D.C.U i).transpose∈pureTopTSpace:=by
  have he:i=4∨i=7∨i=8∨i=9∨i=10:=by simpa [knownPureU] using hi
  rcases he with rfl|rfl|rfl|rfl|rfl <;>apply pureTopTSpace_of_zeros <;>
    simp [Matrix.transpose_apply,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
      M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh]

theorem known_W_pure (i:Fin 11) (hi:i∈knownPureW):(D.C.W i).transpose∈pureTopTSpace:=by
  have he:i=3∨i=5∨i=6∨i=7∨i=8:=by simpa [knownPureW] using hi
  rcases he with rfl|rfl|rfl|rfl|rfl <;>apply pureTopTSpace_of_zeros <;>
    simp [Matrix.transpose_apply,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
      M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh]

theorem pure_U_cap (J:Finset (Fin 10)) (hJ:∀i∈J,D.R.U i 1 0=0):J.card≤5:=by
  apply pureTop_count_le_five (D.C.extend D.R).reverse.rotate D.exact.reverse.rotate knownPureU (by decide) J
  · intro i hi;exact D.known_U_pure i hi
  · intro i hi
    change (D.R.U i).transpose∈pureTopTSpace
    apply pureTopTSpace_of_zeros
    · simpa [Matrix.transpose_apply,hJ i hi] using (D.residual_U_constraints i).1
    · exact hJ i hi
    · exact (D.residual_U_constraints i).2

theorem pure_W_cap (J:Finset (Fin 10)) (hJ:∀i∈J,D.R.W i 1 0=0):J.card≤5:=by
  apply pureTop_count_le_five (D.C.extend D.R).reverse.rotate.rotate D.exact.reverse.rotate.rotate knownPureW (by decide) J
  · intro i hi;exact D.known_W_pure i hi
  · intro i hi
    change (D.R.W i).transpose∈pureTopTSpace
    apply pureTopTSpace_of_zeros
    · simpa [Matrix.transpose_apply,hJ i hi] using (D.residual_W_constraints i).1
    · exact hJ i hi
    · exact (D.residual_W_constraints i).2

end ExactTriangleChart
#print axioms pureTop_count_le_five
#print axioms ExactTriangleChart.pure_U_cap
#print axioms ExactTriangleChart.pure_W_cap
end M3TwoTriangle
