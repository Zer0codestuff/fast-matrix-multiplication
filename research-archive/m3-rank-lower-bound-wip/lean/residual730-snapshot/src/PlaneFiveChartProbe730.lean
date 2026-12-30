import PlaneFiveOldRelations730
/-! Exact common rank-five projected codes and two distinct full probes
for each plane in chart1. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

structure FiveProbe730 (T:Tape730 (K:=K)) (r:Fin 3→K) where
  x : Fin 3→K
  y : Fin 3→K
  ux : ∀j:{i // i∈common730},T.gamma (Matrix.vecMulVec x r) j≠0
  uy : ∀j:{i // i∈common730},T.gamma (Matrix.vecMulVec y r) j≠0
  sep : ∀i j:{k // k∈common730},T.gamma (Matrix.vecMulVec y r) i/T.gamma (Matrix.vecMulVec x r) i=
    T.gamma (Matrix.vecMulVec y r) j/T.gamma (Matrix.vecMulVec x r) j→wRow T r i∈K∙wRow T r j
  rank5 : Module.finrank K (exteriorBeta T r common730).range=5
  rank6 : Module.finrank K (exteriorRelations T common730)=6
  growth : probeCode T r common730 x⊔probeCode T r common730 y=exteriorRelations T common730

theorem chartOne_PU_exact5_probe730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (hplane:plane730 T.reverse vec1=pu5set730):Nonempty (FiveProbe730 T.reverse (vec1:Fin 3→K)):=by
  classical
  let S:=T.reverse
  let I₀:=pu5set730
  have hp0:∀i∈I₀,wRow S vec1 i=0:=by
    intro i hi
    change i∈pu5set730 at hi
    rw [←hplane,mem_plane730] at hi
    exact hi
  have hn:∀i∈Finset.univ\I₀,wRow S vec1 i≠0:=by
    intro i hi hh
    exact (Finset.mem_sdiff.mp hi).2 (by change i∈pu5set730;rw [←hplane,mem_plane730];exact hh)
  have hA1:activeSlice S (Matrix.vecMulVec ![1,1,0] vec1)=A1set:=
    (reverse_alpha730 T vec1 ![1,1,0]).trans C.stations.A1
  have hB1:activeSlice S.rotate.rotate (Matrix.vecMulVec ![1,0,1] vec1)=B1set:=
    (reverse_beta730 T vec1 ![1,0,1]).trans C.stations.B1
  have hOnly:∀H⊆I₀,CAtom S.rotate.rotate H→H=B1set:=by
    intro H hsub hH
    obtain ⟨h3,a,r,ha,hr,hH⟩:=hH
    have hh:CAtom T.rotate.rotate H:=⟨h3,r,a,hr,ha,(reverse_beta730 T r a).symm.trans hH⟩
    rcases C.stations.allB H hh with rfl|rfl
    · have h0:=hp0 0 (hsub (by decide))
      rw [rev730_known_row _ _ _ _ C.U0] at h0
      exact False.elim (vec2_ne730 (by simpa using h0))
    · rfl
  have hRank:=plane_small_projected_rank730 h.reverse vec1 ![1,0,1] vec1 vec1_ne730 v101_ne730 vec1_ne730
    I₀ B1set (by decide) hB1 (by decide) (by decide) (by simp [dotProduct,Fin.sum_univ_three,vec1]) hOnly
  obtain ⟨x,y,hx,hy,hsep,h5,h6,hgrow⟩:=exact_five_probe_growth730 h.reverse ![1,1,0] vec1 v110_ne730 vec1_ne730
    I₀ A1set (by decide) hp0 hn hA1 (by decide) (by decide) hRank
    6 (by decide) (by decide) (chartOne_PU_exact5_no_selector730 h C hplane) (PU_old_shared_relations730 C.stations)
  exact ⟨⟨x,y,hx,hy,hsep,h5,h6,hgrow⟩⟩

theorem chartOne_PV_exact5_probe730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (hplane:plane730 T.rotate.rotate ![1,0,1]=pv5set730):Nonempty (FiveProbe730 T.rotate.rotate (![1,0,1]:Fin 3→K)):=by
  classical
  let S:=T.rotate.rotate
  let I₀:=pv5set730
  let r:Fin 3→K:=![1,0,1]
  have hp0:∀i∈I₀,wRow S r i=0:=by
    intro i hi
    change i∈pv5set730 at hi
    rw [←hplane,mem_plane730] at hi
    exact hi
  have hn:∀i∈Finset.univ\I₀,wRow S r i≠0:=by
    intro i hi hh
    exact (Finset.mem_sdiff.mp hi).2 (by change i∈pv5set730;rw [←hplane,mem_plane730];exact hh)
  have hOnly:∀H⊆I₀,CAtom S.rotate.rotate H→H=A1set:=by
    intro H hsub hH
    rcases C.stations.allA H hH with rfl|rfl
    · have h0:=hp0 0 (hsub (by decide))
      rw [wRow_outer _ _ _ _ _ C.V0] at h0
      exact False.elim (vec0_ne730 (K:=K) (by simpa [r,dotProduct,Fin.sum_univ_three,vec0] using h0))
    · rfl
  have hRank:=plane_small_projected_rank730 h.rotate.rotate r vec1 ![1,1,0] v101_ne730 vec1_ne730 v110_ne730
    I₀ A1set (by decide) C.stations.A1 (by decide) (by decide) (by simp [r,dotProduct,Fin.sum_univ_three,vec1]) hOnly
  obtain ⟨x,y,hx,hy,hsep,h5,h6,hgrow⟩:=exact_five_probe_growth730 h.rotate.rotate vec1 r vec1_ne730 v101_ne730
    I₀ B1set (by decide) hp0 hn C.stations.B1 (by decide) (by decide) hRank
    8 (by decide) (by decide) (chartOne_PV_exact5_no_selector730 h C hplane) (PV_old_shared_relations730 C.stations)
  refine ⟨⟨x,y,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [common730_PV];exact hx
  · rw [common730_PV];exact hy
  · rw [common730_PV];exact hsep
  · rw [common730_PV];exact h5
  · rw [common730_PV];exact h6
  · rw [common730_PV];exact hgrow

#print axioms chartOne_PU_exact5_probe730
#print axioms chartOne_PV_exact5_probe730
end M3Low223
