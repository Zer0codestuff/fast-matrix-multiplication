import ChartOnePUOverlap730
import Chart730Incidence
/-! Close all z≠0 chart1 PU exact-seven planes. If label 5 already
belongs to the seven, use the repaired two-selector overlap argument;
otherwise it provides the forbidden eighth companion label. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem chartOne_C2_column_plane_cap730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T):
    (plane730 T vec0).card≤7:=by
  apply plane730_le_seven h vec2 vec0 vec0 vecJ vec2_ne730 vec0_ne730 vec0_ne730
    (by intro hz;have he:=congrFun hz 0;simpa [vecJ] using he)
    (by rw [C.stations.C2];decide) (by rw [C.stations.C0];decide)
    (by rw [C.stations.C2,C.stations.C0];decide) 2 (by rw [C.stations.C0];decide)
  rw [wRow_outer _ _ _ _ _ C.W2]
  simpa [dotProduct,Fin.sum_univ_three,vec0] using v110_ne730 (K:=K)

theorem chartOne_PU_exact7_nonzero730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (hz:C.z≠0) (h7:(plane730 T.reverse vec1).card=7):False:=by
  classical
  let S:=T.reverse
  let I₀:=plane730 S vec1
  let O:=I₀\B1set
  have hI₀:∀i∈I₀,wRow S vec1 i=0:=by
    intro i hi;exact (mem_plane730 _ _ _).mp hi
  have hn:∀i∈Finset.univ\I₀,wRow S vec1 i≠0:=by
    intro i hi he
    exact (Finset.mem_sdiff.mp hi).2 ((mem_plane730 _ _ _).mpr he)
  have h5in:pu5set730⊆I₀:=chartOne_PU_in C
  have hL:B1set⊆I₀:=(show B1set⊆pu5set730 by decide).trans h5in
  have h9:9∈I₀:=h5in (by decide)
  have h10:10∈I₀:=h5in (by decide)
  have h11:11∉I₀:=fun hh=>hz ((chartOne_PU_11 C).mp hh)
  have h12:12∉I₀:=by
    intro hi
    have hh:=hI₀ 12 hi
    rw [rev730_known_row _ _ _ _ C.U12] at hh
    exact vec2_ne730 (by simpa [vec1] using hh)
  have hA1:activeSlice S (Matrix.vecMulVec ![1,1,0] vec1)=A1set:=
    (reverse_alpha730 T vec1 ![1,1,0]).trans C.stations.A1
  have h4:4∉I₀:=by
    intro hi
    exact old_station_crosses730 S ![1,1,0] vec1 4 (by rw [hA1];decide) hi
  have hB1:activeSlice S.rotate.rotate (Matrix.vecMulVec ![1,0,1] vec1)=B1set:=
    (reverse_beta730 T vec1 ![1,0,1]).trans C.stations.B1
  have hOnly:∀H⊆I₀,CAtom S.rotate.rotate H→H=B1set:=by
    intro H hsub hH
    obtain ⟨h3,a,r,ha,hr,hH⟩:=hH
    have hh:CAtom T.rotate.rotate H:=⟨h3,r,a,hr,ha,(reverse_beta730 T r a).symm.trans hH⟩
    rcases C.stations.allB H hh with rfl|rfl
    · have h0:=hI₀ 0 (hsub (by decide))
      rw [rev730_known_row _ _ _ _ C.U0] at h0
      exact False.elim (vec2_ne730 (by simpa using h0))
    · rfl
  obtain ⟨E⟩:=exact_plane7_mixed730 h.reverse (by simp) ![1,1,0] vec1 ![1,0,1] vec1
    v110_ne730 vec1_ne730 v101_ne730 vec1_ne730 (by rw [hA1];decide) I₀ B1set h7 hI₀ hn
    hB1 (by decide) hL (by simp [dotProduct,Fin.sum_univ_three,vec1]) hOnly
  by_cases h5:5∈I₀
  · exact chartOne_PU_overlap730 h C I₀ h7 rfl hL h5 h9 h10 h11 h12 h4 E
  have hsup:activeSlice T.rotate.rotate (Matrix.vecMulVec E.b E.t)=insert E.l (I₀\B1set):=by
    rw [←reverse_beta730];exact E.hsupport
  have hkill (i:Fin 21) (hi:i∉I₀):T.beta (Matrix.vecMulVec E.b E.t) i=0:=by
    by_contra hn
    have hh:i∈activeSlice T.rotate.rotate (Matrix.vecMulVec E.b E.t):=by simpa [activeSlice,MatrixTape.beta] using hn
    rw [hsup] at hh
    rcases Finset.mem_insert.mp hh with he|hm
    · exact hi (he.symm▸hL E.hl)
    · exact hi (Finset.mem_sdiff.mp hm).1
  have ht1:E.t 1=0:=by simpa [dotProduct,Fin.sum_univ_three,vec1] using E.htplane
  have hb0:E.b 0=0:=chartOne_PU_C2_normal C E.b E.t E.ht ht1 (hkill 11 h11) (hkill 12 h12)
  have hspan:activeU T.rotate.rotate O=pointBank E.b⊔K∙T.W E.l:=by
    simpa [O,MatrixTape.reverse,MatrixTape.rotate] using E.hUspan
  have hLzero:∀i∈B1set,wRow T vec0 i=0:=by
    intro i hi
    simp [B1set] at hi
    rcases hi with rfl|rfl|rfl
    · rw [wRow_outer _ _ _ _ _ C.W1];simp [dotProduct,Fin.sum_univ_three,vec0,vec1]
    · rw [wRow_outer _ _ _ _ _ C.W3];simp [dotProduct,Fin.sum_univ_three,vec0,vec1]
    · rw [wRow_outer _ _ _ _ _ C.W8];simp [dotProduct,Fin.sum_univ_three,vec0,vec1]
  have hdot:dotProduct vec0 E.b=0:=by simpa [dotProduct,Fin.sum_univ_three,vec0] using hb0
  have hsub:I₀⊆plane730 T vec0:=by
    intro i hi
    rw [mem_plane730]
    by_cases hj:i∈B1set
    · exact hLzero i hj
    · apply wRow_join_zero730 vec0 E.b E.l i hdot (hLzero _ E.hl)
      rw [←hspan]
      exact activeU_mem T.rotate.rotate O i (Finset.mem_sdiff.mpr ⟨hi,hj⟩)
  have hh:5∈plane730 T vec0:=by
    rw [mem_plane730,wRow_outer _ _ _ _ _ C.W5]
    simp [dotProduct,Fin.sum_univ_three,vec0,vec2]
  have hsub':insert 5 I₀⊆plane730 T vec0:=by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hm
    · exact hh
    · exact hsub hm
  have hcap:=chartOne_C2_column_plane_cap730 h C
  have hc:=Finset.card_le_card hsub'
  rw [Finset.card_insert_of_notMem h5,h7] at hc
  omega

#print axioms chartOne_C2_column_plane_cap730
#print axioms chartOne_PU_exact7_nonzero730
end M3Low223
