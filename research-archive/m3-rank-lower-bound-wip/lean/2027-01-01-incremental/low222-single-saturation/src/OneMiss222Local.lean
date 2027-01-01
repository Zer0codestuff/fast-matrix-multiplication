import OneMiss222Six
import OneMiss222Eight

open scoped Matrix BigOperators
namespace M3Single222
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Low223 M3OneMiss M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem one_miss222_local_impossible {T:Tape} (h:T.BrentExact) (D:M3Single222.OneMiss222Data (K:=K) (I:=Fin 21) T):False:=by
  classical
  let I₀:=planeLabels T D.toOneMiss222Stations.r
  have hsub:D.I₆⊆I₀:=fun i hi=>(mem_planeLabels T _ i).mpr (D.I₆zero i hi)
  have hlo:=Finset.card_le_card hsub
  rw [D.I₆card] at hlo
  have hhi:I₀.card≤8:=planeLabels_le_eight h (by simp) D.toOneMiss222Stations.r D.toOneMiss222Stations.rNZ
  have hplane:∀i∈I₀,wRow T D.toOneMiss222Stations.r i=0:=fun i hi=>(mem_planeLabels T _ i).mp hi
  have hn:∀i∈Finset.univ\I₀,wRow T D.toOneMiss222Stations.r i≠0:=by
    intro i hi hz
    exact (Finset.mem_sdiff.mp hi).2 ((mem_planeLabels T _ i).mpr hz)
  have hc:I₀.card=6∨I₀.card=7∨I₀.card=8:=by omega
  rcases hc with h6|h7|h8
  · have he:D.I₆=I₀:=Finset.eq_of_subset_of_card_le hsub (by rw [D.I₆card,h6])
    exact one_miss222_exact6 h D (by rw [he];exact hn)
  · exact one_miss_exact7 h (by simp) D.toOneMiss222Stations.r D.toOneMiss222Stations.a D.toOneMiss222Stations.rNZ D.toOneMiss222Stations.aNZ D.toOneMiss222Stations.C3 (D.toOneMiss222Stations.t 0) (D.toOneMiss222Stations.b 0)
      (D.toOneMiss222Stations.tNZ 0) (D.toOneMiss222Stations.bNZ 0) (D.toOneMiss222Stations.miss_orth h D.missDisjoint) I₀ (D.toOneMiss222Stations.B 0) (D.toOneMiss222Stations.A 1) h7 hplane hn
      (D.toOneMiss222Stations.Beq 0) (D.toOneMiss222Stations.Bcard 0) (D.missed.trans hsub)
      (fun G hG hAtom=>D.toOneMiss222Stations.only_old_B_in_plane D.otherHit I₀ hplane G hG hAtom)
      (D.toOneMiss222Stations.p 1) (D.toOneMiss222Stations.pNZ 1) (D.toOneMiss222Stations.Acard 1) D.missA1 (D.toOneMiss222Stations.W_A_row h 1) D.e D.f D.efNe
      (Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp D.ePlane).1,(Finset.mem_sdiff.mp D.ePlane).2⟩)
      (Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp D.fPlane).1,(Finset.mem_sdiff.mp D.fPlane).2⟩)
      D.eA1 D.fA1
  · exact one_miss222_exact8 h D I₀ h8 hsub hplane

#print axioms one_miss222_local_impossible
end M3Single222
