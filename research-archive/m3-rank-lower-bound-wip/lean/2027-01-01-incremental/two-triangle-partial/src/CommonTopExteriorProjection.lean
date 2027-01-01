import LiteralRestrictedIndices

/-! Concrete exterior projection of the native rowplane ann e1.
The quotient projection is equivalent to the literal second column;
all quotient-rank bounds imply the corresponding column-rank bound.
The proof uses the universal quotient lifting property. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def colOne:Mat3 K→ₗ[K]Vec3 K where
  toFun M:=M.col 1
  map_add' x y:=rfl
  map_smul' c x:=rfl

theorem colOne_ker: (colOne (K:=K)).ker=rowOnlyBank (P:=Fin 3) rowPlane1:=by
  classical
  apply le_antisymm
  · intro M hM j
    apply (rowPlane1_mem _).mpr
    exact congrFun (LinearMap.mem_ker.mp hM) j
  · intro M hM
    apply LinearMap.mem_ker.mpr
    funext j
    exact (rowPlane1_mem _).mp (hM j)

def colOneQuot:(Mat3 K ⧸ rowOnlyBank (P:=Fin 3) (rowPlane1 (K:=K)))→ₗ[K]Vec3 K:=
  (rowOnlyBank (P:=Fin 3) (rowPlane1 (K:=K))).liftQ (colOne (K:=K)) (by rw [colOne_ker])

theorem colOneQuot_mk (M:Mat3 K):colOneQuot ((rowOnlyBank (P:=Fin 3) (rowPlane1 (K:=K))).mkQ M)=colOne M:=rfl

theorem colOne_span_eq_map (v:I→Mat3 K) (G:Finset I):
    labelSpan (K:=K) (fun i=>colOne (v i)) G=(labelSpan (K:=K) (fun i=>(rowOnlyBank (P:=Fin 3) (rowPlane1 (K:=K))).mkQ (v i)) G).map (colOneQuot (K:=K)):=by
  classical
  unfold labelSpan
  rw [Submodule.map_span]
  congr 1
  ext y;constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,colOneQuot_mk _⟩
  · rintro ⟨z,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(colOneQuot_mk _).symm⟩

theorem colOne_span_rank_le (v:I→Mat3 K) (G:Finset I):
    Module.finrank K (labelSpan (K:=K) (fun i=>colOne (v i)) G)≤
      Module.finrank K (labelSpan (K:=K) (fun i=>(rowOnlyBank (P:=Fin 3) (rowPlane1 (K:=K))).mkQ (v i)) G):=by
  rw [colOne_span_eq_map]
  exact Submodule.finrank_map_le _ _

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem commonTop_col_survivor_budget (Z:Finset TriangleSlots)
    (hli:LinearIndependent K (fun i:{i // i∈Z}=>topTwoRows ((D.C.extend D.R).U i))):
    Module.finrank K (labelSpan (K:=K) (fun i=>colOne ((D.C.extend D.R).V i)) (D.commonTopSupport\Z))+6≤(D.commonTopSupport\Z).card:=by
  classical
  have hr:=colOne_span_rank_le (D.C.extend D.R).V (D.commonTopSupport\Z)
  have hb:=D.commonTop_survivor_budget Z hli
  change Module.finrank K (labelSpan (K:=K) (fun i=>(rowOnlyBank (P:=Fin 3) (rowPlane1 (K:=K))).mkQ ((D.C.extend D.R).V i)) (D.commonTopSupport\Z))+6≤(D.commonTopSupport\Z).card at hb
  omega

end ExactTriangleChart
#print axioms colOne_ker
#print axioms colOne_span_rank_le
#print axioms ExactTriangleChart.commonTop_col_survivor_budget
end M3TwoTriangle
