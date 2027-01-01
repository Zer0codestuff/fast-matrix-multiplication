import TriangleSupportSets
import VGroupMixedSupport

namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
variable {D:ExactTriangleChart K} {J:Finset (Fin 10)}

-- Fully literal vanishing of the two physical annihilators.
theorem dyad_left_apply_zero (p a b:Vec3 K) (h:dotProduct p a=0):leftApply p (dyad a b)=0:=by
  rw [leftApply_eq_vecMul]
  funext j
  change (∑ i:Fin 3,p i*(a i*b j))= (0:Vec3 K) j
  rw [Pi.zero_apply]
  calc
    _=(∑ i:Fin 3,p i*a i)*b j:=by simp [Finset.sum_mul,mul_assoc]
    _=0:=by rw [←dotProduct,h,zero_mul]

theorem dyad_transpose_eq (a b:Vec3 K):(dyad a b).transpose=dyad b a:=by
  ext i j;simp [dyad,Matrix.vecMulVec_apply,mul_comm]

namespace VFullactiveGroup
variable (G:VFullactiveGroup D J)

theorem mixed_col_group_not_three (hJ:J.card=3) (hx:∀x:G.E,G.physical x 1 0=0)
    (hc:∀x:G.E,(G.physical x).col 0=0):False:=by
  let t:Vec3 K:=![G.θ 0,0,G.θ 1]
  let r:Vec3 K:=![0,-G.η 0,G.η 1]
  obtain ⟨p,hp,hp₀,hpt⟩:=common_two_rows_kernel (![0,1,0]:Vec3 K) t
  obtain ⟨q,hq,hq₀,hqr⟩:=common_two_rows_kernel (![0,1,0]:Vec3 K) r
  let L:=oldKnownSet mixedColKnown J
  have hL:L.card≤10:=by
    have hh:=oldKnownSet_card_le mixedColKnown J
    have hg:mixedColKnown.card=7:=by decide
    change L.card≤_ at hh
    omega
  have hb:∀i∉L,(D.C.extend D.R).rotate.rotate.gamma (normalB (K:=K) 0) i=0:=by
    intro i hi
    by_contra hn
    have hm:i∈activeSlice (D.C.extend D.R).rotate.rotate (normalB (K:=K) 0):=by simp [activeSlice,hn]
    rw [D.B_support 0] at hm
    rcases i with i|i
    · apply hi;apply (oldKnownSet_inl_iff _ _ _).mpr
      have hinc:∀j:Fin 11,Sum.inl j∈stationSet (Bidx 0)→j∈mixedColKnown:=by decide
      exact hinc i hm
    · exact stationSet_inr _ _ hm
  have hp0:dotProduct p (![0,1,0]:Vec3 K)=0:=by rw [dotProduct_comm];exact hp₀
  have hpt':dotProduct p t=0:=by rw [dotProduct_comm];exact hpt
  have hq0:dotProduct q (![0,1,0]:Vec3 K)=0:=by rw [dotProduct_comm];exact hq₀
  have hqr':dotProduct q r=0:=by rw [dotProduct_comm];exact hqr
  have hP:∀C∈G.physical.range,leftApply p C=0:=by
    rintro C ⟨x,rfl⟩
    obtain ⟨z,hz0,hz1,he⟩:=G.colzero_plane_coordinates x (hx x) (hc x)
    have he':G.physical x=dyad (z 2 • (![0,1,0]:Vec3 K)+z 3 • t) r:=by
      rw [he];ext i j;fin_cases i <;>fin_cases j <;>simp [planeMatrix,dyad,t,r,hz0,hz1,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> (first | exact Or.inl True.intro | trivial | ring) <;> simp
    rw [he']
    apply dyad_left_apply_zero
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hp0,hpt'];simp
  have hQ:∀C∈G.physical.range,leftApply q C.transpose=0:=by
    rintro C ⟨x,rfl⟩
    obtain ⟨z,hz0,hz1,he⟩:=G.colzero_plane_coordinates x (hx x) (hc x)
    have he':G.physical x=dyad (z 2 • (![0,1,0]:Vec3 K)+z 3 • t) r:=by
      rw [he];ext i j;fin_cases i <;>fin_cases j <;>simp [planeMatrix,dyad,t,r,hz0,hz1,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> (first | exact Or.inl True.intro | trivial | ring) <;> simp
    rw [he',dyad_transpose_eq]
    exact dyad_left_apply_zero _ _ _ hqr'
  have hB:normalB (K:=K) 0=dyad ![0,1,0] ![0,1,0]:=by simp [normalB,flip2]
  apply plane_adjoin_support_impossible D.exact.rotate.rotate G.physical.range (G.physical_range_dim_two hJ)
    (normalB 0) (G.old_B_not_in_range 0) (G.old_B_nonzero 0) L hL (G.mixed_col_supported hx hc) hb
    p q hp hq hP hQ
  · rw [hB];exact dyad_left_apply_zero _ _ _ hp0
  · rw [hB,dyad_transpose_eq];exact dyad_left_apply_zero _ _ _ hq0

theorem mixed_row_group_not_three (hJ:J.card=3) (hx:∀x:G.E,G.physical x 1 0=0)
    (hc:∀x:G.E,(G.physical x).row 1=0):False:=by
  let t:Vec3 K:=![G.θ 0,0,G.θ 1]
  let r:Vec3 K:=![0,-G.η 0,G.η 1]
  obtain ⟨p,hp,hp₀,hpt⟩:=common_two_rows_kernel (![1,0,0]:Vec3 K) t
  obtain ⟨q,hq,hq₀,hqr⟩:=common_two_rows_kernel (![1,1,0]:Vec3 K) r
  let L:=oldKnownSet mixedRowKnown J
  have hL:L.card≤10:=by
    have hh:=oldKnownSet_card_le mixedRowKnown J
    have hg:mixedRowKnown.card=7:=by decide
    change L.card≤_ at hh
    omega
  have hb:∀i∉L,(D.C.extend D.R).rotate.rotate.gamma (normalB (K:=K) 1) i=0:=by
    intro i hi
    by_contra hn
    have hm:i∈activeSlice (D.C.extend D.R).rotate.rotate (normalB (K:=K) 1):=by simp [activeSlice,hn]
    rw [D.B_support 1] at hm
    rcases i with i|i
    · apply hi;apply (oldKnownSet_inl_iff _ _ _).mpr
      have hinc:∀j:Fin 11,Sum.inl j∈stationSet (Bidx 1)→j∈mixedRowKnown:=by decide
      exact hinc i hm
    · exact stationSet_inr _ _ hm
  have hp0:dotProduct p (![1,0,0]:Vec3 K)=0:=by rw [dotProduct_comm];exact hp₀
  have hpt':dotProduct p t=0:=by rw [dotProduct_comm];exact hpt
  have hq0:dotProduct q (![1,1,0]:Vec3 K)=0:=by rw [dotProduct_comm];exact hq₀
  have hqr':dotProduct q r=0:=by rw [dotProduct_comm];exact hqr
  have hP:∀C∈G.physical.range,leftApply p C=0:=by
    rintro C ⟨x,rfl⟩
    obtain ⟨z,hz0,hz2,he⟩:=G.rowzero_plane_coordinates x (hx x) (hc x)
    have he':G.physical x=dyad t (z 1 • (![1,1,0]:Vec3 K)+z 3 • r):=by
      rw [he];ext i j;fin_cases i <;>fin_cases j <;>simp [planeMatrix,dyad,t,r,hz0,hz2,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> (first | exact Or.inl True.intro | trivial | ring) <;> simp
    rw [he']
    exact dyad_left_apply_zero _ _ _ hpt'
  have hQ:∀C∈G.physical.range,leftApply q C.transpose=0:=by
    rintro C ⟨x,rfl⟩
    obtain ⟨z,hz0,hz2,he⟩:=G.rowzero_plane_coordinates x (hx x) (hc x)
    have he':G.physical x=dyad t (z 1 • (![1,1,0]:Vec3 K)+z 3 • r):=by
      rw [he];ext i j;fin_cases i <;>fin_cases j <;>simp [planeMatrix,dyad,t,r,hz0,hz2,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> (first | exact Or.inl True.intro | trivial | ring) <;> simp
    rw [he',dyad_transpose_eq]
    apply dyad_left_apply_zero
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hq0,hqr'];simp
  have hB:normalB (K:=K) 1=dyad ![1,0,0] ![1,1,0]:=by simp [normalB,flip2]
  apply plane_adjoin_support_impossible D.exact.rotate.rotate G.physical.range (G.physical_range_dim_two hJ)
    (normalB 1) (G.old_B_not_in_range 1) (G.old_B_nonzero 1) L hL (G.mixed_row_supported hx hc) hb
    p q hp hq hP hQ
  · rw [hB];exact dyad_left_apply_zero _ _ _ hp0
  · rw [hB,dyad_transpose_eq];exact dyad_left_apply_zero _ _ _ hq0

end VFullactiveGroup
#print axioms VFullactiveGroup.mixed_col_group_not_three
#print axioms VFullactiveGroup.mixed_row_group_not_three
end M3TwoTriangle
