import OneMiss222Companion
import OneMissPlane
import TwinPlaneSplit

open scoped Matrix BigOperators
namespace M3Single222
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Low223 M3OneMiss M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 1000000 in
theorem one_miss222_exact8 {T:Tape} (h:T.BrentExact) (D:M3Single222.OneMiss222Data (K:=K) (I:=Fin 21) T)
    (I₀:Finset (Fin 21)) (h8:I₀.card=8) (hJ:D.I₆⊆I₀)
    (hplane:∀i∈I₀,wRow T D.toOneMiss222Stations.r i=0):False:=by
  classical
  have hmin:=exact_minimal21 h (by simp)
  obtain ⟨S⟩:=saturated_W_plane8_full_split hmin (by simp) (by simp) (by simp)
    (by simp) (exact_plane_capacity8 h.rotate.rotate (by simp))
    (exact_point_capacity3 h.reverse.rotate (by simp)) (exact_fullrow_four_capacity h (by simp))
    D.toOneMiss222Stations.a D.toOneMiss222Stations.r D.toOneMiss222Stations.aNZ D.toOneMiss222Stations.rNZ D.toOneMiss222Stations.C3 I₀ h8 hplane
  let G:=S.group 0∪D.toOneMiss222Stations.C
  let w:=S.normal 1
  have hg (i:Fin 21) (hi:i∈S.group 0):i∉I₀∧i∉D.toOneMiss222Stations.C:=by
    have he: i∈S.group 0∪S.group 1:=Finset.mem_union.mpr (Or.inl hi)
    have he':= (S.exterior i).mp he
    rw [D.toOneMiss222Stations.Ceq] at he'
    exact he'
  have hdisL:=D.toOneMiss222Stations.station_disjoint_plane I₀ hplane
  have hd:Disjoint G I₀:=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    rcases Finset.mem_union.mp hi with hi|hi
    · exact (hg i hi).1 hj
    · exact Finset.disjoint_left.mp hdisL hi hj
  have hc:G.card=8:=by
    change (S.group 0∪D.toOneMiss222Stations.C).card=8
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun i hi hj=>(hg i hi).2 hj)),S.groupCard,D.toOneMiss222Stations.Ccard]
  have hp:∀i∈G,wRow T.rotate w i=0:=by
    intro i hi
    apply (wRow_eq_zero_iff T.rotate w i).mpr
    change T.U i∈columnBank (dotLin w).ker
    rcases Finset.mem_union.mp hi with hi|hi
    · exact S.companion 0 1 (by decide) i hi
    · have hU:T.U i∈pointBank D.toOneMiss222Stations.a:=by
        rw [←rankOne_support3_bank h D.toOneMiss222Stations.a D.toOneMiss222Stations.r D.toOneMiss222Stations.aNZ D.toOneMiss222Stations.rNZ (by simp) D.toOneMiss222Stations.C3]
        exact activeU_mem T _ i (D.toOneMiss222Stations.Ceq.symm ▸ hi)
      intro col
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hU col)
      rw [←hc]
      exact Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr (S.normalStationZero 1))
  exact D.companion_impossible h (by simp) I₀ G hJ w (S.normalNonzero 1) hc hd hp
    (fun i hi=>Finset.mem_union.mpr (Or.inr hi))

#print axioms one_miss222_exact8
end M3Single222
