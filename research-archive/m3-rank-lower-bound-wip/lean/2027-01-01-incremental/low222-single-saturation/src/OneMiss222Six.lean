import OneMiss222Companion
import OneMissSix

open scoped Matrix BigOperators
namespace M3Single222
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Low223 M3OneMiss M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 1000000 in
theorem one_miss222_exact6 {T:Tape} (h:T.BrentExact) (D:M3Single222.OneMiss222Data (K:=K) (I:=Fin 21) T)
    (hn:∀i∈Finset.univ\D.I₆,wRow T D.toOneMiss222Stations.r i≠0):False:=by
  classical
  let I₀:=D.I₆
  have hRank:=plane_small_projected_rank730 h D.toOneMiss222Stations.r (D.toOneMiss222Stations.t 0) (D.toOneMiss222Stations.b 0) D.toOneMiss222Stations.rNZ (D.toOneMiss222Stations.tNZ 0) (D.toOneMiss222Stations.bNZ 0)
    I₀ (D.toOneMiss222Stations.B 0) D.I₆card.le (D.toOneMiss222Stations.Beq 0) (D.toOneMiss222Stations.Bcard 0) D.missed (D.toOneMiss222Stations.miss_orth h D.missDisjoint)
    (fun G hG hAtom=>D.toOneMiss222Stations.only_old_B_in_plane D.otherHit I₀ D.I₆zero G hG hAtom)
  have hrow:∀i∈D.toOneMiss222Stations.C,T.V i∈rowOnlyBank (K∙D.toOneMiss222Stations.r):=by
    intro i hi
    exact rankOne_support3_transpose_bank h D.toOneMiss222Stations.a D.toOneMiss222Stations.r D.toOneMiss222Stations.aNZ D.toOneMiss222Stations.rNZ (by simp) D.toOneMiss222Stations.C3 i (by rwa [D.toOneMiss222Stations.Ceq])
  have hxJ:D.X∈Finset.univ\I₀:=by
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hi=>Finset.disjoint_left.mp
      (D.toOneMiss222Stations.station_disjoint_plane I₀ D.I₆zero) D.Xold hi⟩
  rcases plane_six_probe_hyperplane730 h D.toOneMiss222Stations.r D.toOneMiss222Stations.rNZ I₀ D.toOneMiss222Stations.C D.I₆card D.I₆zero hn hRank hrow
    D.X D.Xold hxJ with hs|hp
  · obtain ⟨q,p,hq,hp,hα,hsel⟩:=hs
    exact one_miss_selector_impossible h D.toOneMiss222Stations.a D.toOneMiss222Stations.r q p (D.toOneMiss222Stations.t 0) (D.toOneMiss222Stations.b 0) D.toOneMiss222Stations.aNZ D.toOneMiss222Stations.rNZ hq hp (D.toOneMiss222Stations.tNZ 0) (D.toOneMiss222Stations.bNZ 0)
      D.toOneMiss222Stations.C3 I₀ (D.toOneMiss222Stations.B 0) D.I₆zero (D.toOneMiss222Stations.Beq 0) (D.toOneMiss222Stations.Bcard 0) D.missed D.X (by rw [D.toOneMiss222Stations.Ceq];exact D.Xold)
      hα hsel (D.toOneMiss222Stations.q 0) (D.toOneMiss222Stations.p 0) (D.toOneMiss222Stations.q 1) (D.toOneMiss222Stations.p 1) (D.toOneMiss222Stations.qNZ 0) (D.toOneMiss222Stations.pNZ 0) (D.toOneMiss222Stations.qNZ 1) (D.toOneMiss222Stations.pNZ 1)
      (D.toOneMiss222Stations.A3 0) (D.toOneMiss222Stations.A3 1) D.toOneMiss222Stations.Arows (by rw [D.toOneMiss222Stations.Aeq];exact D.XnotA0) (by rw [D.toOneMiss222Stations.Aeq];exact D.XnotA1)
      (by intro H hH;rw [D.toOneMiss222Stations.Aeq,D.toOneMiss222Stations.Aeq];exact D.toOneMiss222Stations.Acover H hH)
      (by intro i hi;rw [D.toOneMiss222Stations.Aeq,D.toOneMiss222Stations.Aeq];exact D.extras i hi)
  · obtain ⟨x,y,hxy⟩:=hp
    obtain ⟨H,K',w,hw,h7,h5,hH,hK,hcomp,hW,hK3⟩:=
      exact_six_partition730 h D.toOneMiss222Stations.a D.toOneMiss222Stations.r D.toOneMiss222Stations.aNZ D.toOneMiss222Stations.rNZ I₀ D.toOneMiss222Stations.C D.I₆card D.I₆zero hn
        D.toOneMiss222Stations.Ceq D.toOneMiss222Stations.Ccard hRank D.X D.Xold hxJ x y hxy
    have hc:=high_group_companion730 h D.toOneMiss222Stations.r w D.toOneMiss222Stations.rNZ hw I₀ H D.toOneMiss222Stations.C K'
      D.I₆card D.I₆zero hH h7 D.toOneMiss222Stations.Ccard hcomp hW hK3
    dsimp only at hc
    let G:=(Finset.univ\I₀)\H
    have hd:Disjoint G I₀:=by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2 hj
    exact D.companion_impossible h (by simp) I₀ G (by rfl) w hw hc.1 hd hc.2.1
      (by intro i hi;change i∈(Finset.univ\I₀)\H;rw [hcomp];exact Finset.mem_union.mpr (Or.inl hi))

#print axioms one_miss222_exact6
end M3Single222
