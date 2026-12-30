import PlaneSixExclusion730
import ChartSelectorExtra730
/-! Exact-six contradiction in both oriented 730 planes,
using the proved general physical terminal. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem chartOne_PU_exact6_impossible730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (I₀:Finset (Fin 21)) (hI₀:I₀=plane730 T.reverse vec1) (h6:I₀.card=6)
    (hNoSel:∀q p:(Fin 3→K),q≠0→p≠0→T.reverse.alpha (Matrix.vecMulVec q p) 6=1→
      (∀i∉I₀,i≠6→T.reverse.alpha (Matrix.vecMulVec q p) i=0)→False):False:=by
  classical
  let S:=T.reverse
  have hplane:∀i∈I₀,wRow S vec1 i=0:=by intro i hi;rw [hI₀,mem_plane730] at hi;exact hi
  have hn:∀i∈Finset.univ\I₀,wRow S vec1 i≠0:=by
    intro i hi hh;exact (Finset.mem_sdiff.mp hi).2 (by rw [hI₀,mem_plane730];exact hh)
  have hA1:activeSlice S (Matrix.vecMulVec ![1,1,0] vec1)=A1set:=
    (reverse_alpha730 T vec1 ![1,1,0]).trans C.stations.A1
  have hB1:activeSlice S.rotate.rotate (Matrix.vecMulVec ![1,0,1] vec1)=B1set:=
    (reverse_beta730 T vec1 ![1,0,1]).trans C.stations.B1
  have hB0:activeSlice S.rotate.rotate (Matrix.vecMulVec ![1,1,0] vec0)=B0set:=
    (reverse_beta730 T vec0 ![1,1,0]).trans C.stations.B0
  have hOnly:∀H⊆I₀,CAtom S.rotate.rotate H→H=B1set:=by
    intro H hsub hH
    obtain ⟨h3,a,r,ha,hr,hH⟩:=hH
    have hh:CAtom T.rotate.rotate H:=⟨h3,r,a,hr,ha,(reverse_beta730 T r a).symm.trans hH⟩
    rcases C.stations.allB H hh with rfl|rfl
    · have h0:=hplane 0 (hsub (by decide))
      rw [rev730_known_row _ _ _ _ C.U0] at h0
      exact False.elim (vec2_ne730 (by simpa using h0))
    · rfl
  have hmiss:B1set⊆I₀:=by rw [hI₀];exact (show B1set⊆pu5set730 by decide).trans (chartOne_PU_in C)
  have hX:6∈Finset.univ\I₀:=by
    rw [hI₀]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,old_station_crosses730 S ![1,1,0] vec1 6 (by rw [hA1];decide)⟩
  have hC:∀L,CAtom S.rotate L→L=C0set∨L=C1set∨L=C2set:=by
    intro L hL
    obtain ⟨h3,a,r,ha,hr,hL⟩:=hL
    exact C.stations.allC L ⟨h3,r,a,hr,ha,(activeSlice_reverse_rotate_outer T r a).symm.trans hL⟩
  have hC0:activeSlice S.rotate (Matrix.vecMulVec vecJ vec0)=C0set:=
    (activeSlice_reverse_rotate_outer T vec0 vecJ).trans C.stations.C0
  have hk:9∈I₀:=by rw [hI₀];exact chartOne_PU_in C (by decide)
  exact exact_six_exclusion730 h.reverse ![1,1,0] vec1 ![1,0,1] vec1 ![1,1,0] vec0
    v110_ne730 vec1_ne730 v101_ne730 vec1_ne730 v110_ne730 vec0_ne730
    I₀ A1set B1set h6 hplane hn hA1 (by decide) hB1 (by decide) hmiss
    (by simp [dotProduct,Fin.sum_univ_three,vec1]) hOnly
    (by rw [hB0];decide) (by rw [hB0,hB1];decide) 2 (by decide) (by rw [hB0];decide)
    6 (by decide) hX hNoSel C0set C1set C2set hC vecJ vec0
    (by intro hz;have he:=congrFun hz 0;simpa [vecJ] using he) vec0_ne730
    hC0 (by decide) (by decide) 2 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) hk

theorem chart_PV_exact6_impossible730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (r:(Fin 3→K)) (hr:r≠0) (hr0:r 0=1) (hr1:r 1=0)
    (C:Station730 T r) (hV0:T.V 0=Matrix.vecMulVec vec0 vec0)
    (I₀:Finset (Fin 21)) (hI₀:I₀=plane730 T.rotate.rotate r) (h6:I₀.card=6)
    (hmiss:A1set⊆I₀) (hk:9∈I₀)
    (hNoSel:∀q p:(Fin 3→K),q≠0→p≠0→T.rotate.rotate.alpha (Matrix.vecMulVec q p) 8=1→
      (∀i∉I₀,i≠8→T.rotate.rotate.alpha (Matrix.vecMulVec q p) i=0)→False):False:=by
  classical
  let S:=T.rotate.rotate
  have hplane:∀i∈I₀,wRow S r i=0:=by intro i hi;rw [hI₀,mem_plane730] at hi;exact hi
  have hn:∀i∈Finset.univ\I₀,wRow S r i≠0:=by
    intro i hi hh;exact (Finset.mem_sdiff.mp hi).2 (by rw [hI₀,mem_plane730];exact hh)
  have hOnly:∀H⊆I₀,CAtom S.rotate.rotate H→H=A1set:=by
    intro H hsub hH
    rcases C.allA H hH with rfl|rfl
    · have h0:=hplane 0 (hsub (by decide))
      rw [wRow_outer _ _ _ _ _ hV0] at h0
      exact False.elim (vec0_ne730 (K:=K) (by simpa [dotProduct,Fin.sum_univ_three,vec0,hr0] using h0))
    · rfl
  have hX:8∈Finset.univ\I₀:=by
    rw [hI₀]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,old_station_crosses730 S vec1 r 8 (by rw [C.B1];decide)⟩
  have hA0:activeSlice S.rotate.rotate (Matrix.vecMulVec vec0 ![0,1,1])=A0set:=C.A0
  have hA1:activeSlice S.rotate.rotate (Matrix.vecMulVec vec1 ![1,1,0])=A1set:=C.A1
  exact exact_six_exclusion730 h.rotate.rotate vec1 r vec1 ![1,1,0] vec0 ![0,1,1]
    vec1_ne730 hr vec1_ne730 v110_ne730 vec0_ne730 v011_ne730
    I₀ B1set A1set h6 hplane hn C.B1 (by decide) C.A1 (by decide) hmiss
    (by simp [dotProduct,Fin.sum_univ_three,vec1,hr1]) hOnly
    (by rw [hA0];decide) (by rw [hA0,hA1];decide) 1 (by decide) (by rw [hA0];decide)
    8 (by decide) hX hNoSel C0set C1set C2set C.allC vec0 vecJ vec0_ne730
    (by intro hz;have he:=congrFun hz 0;simpa [vecJ] using he)
    C.C0 (by decide) (by decide) 3 1 9 (by decide) (by decide) (by decide) (by decide) (by decide) hk

#print axioms chartOne_PU_exact6_impossible730
#print axioms chart_PV_exact6_impossible730
end M3Low223
