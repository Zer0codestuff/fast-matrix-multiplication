import ChartOnePVOverlap730
import ChartOnePUSeven730
/-! Close all chart1 PV exact-seven planes, including the covered-extra
label 7 by the companion two-selector proof. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem chartOne_C2_row_plane_cap730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T):
    (plane730 T.reverse.rotate vec2).card≤7:=by
  let S:=T.reverse.rotate
  have hC2:activeSlice S (Matrix.vecMulVec vec0 vec2)=C2set:=
    (activeSlice_reverse_rotate_outer T vec2 vec0).trans C.stations.C2
  have hC1:activeSlice S (Matrix.vecMulVec vec1 vec1)=C1set:=
    (activeSlice_reverse_rotate_outer T vec1 vec1).trans C.stations.C1
  apply plane730_le_seven h.reverse.rotate vec0 vec1 vec2 vec1 vec0_ne730 vec1_ne730 vec2_ne730 vec1_ne730
    (by rw [hC2];decide) (by rw [hC1];decide)
    (by rw [hC2,hC1];decide) 1 (by rw [hC1];decide)
  have hh:S.W 1=Matrix.vecMulVec ![0,1,1] vec1:=by
    change (T.W 1).transpose=_
    rw [C.W1,Matrix.transpose_vecMulVec]
  rw [wRow_outer _ _ _ _ _ hh]
  simpa [dotProduct,Fin.sum_univ_three,vec2] using vec1_ne730 (K:=K)

theorem chartOne_PV_exact7_730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (h7:(plane730 T.rotate.rotate ![1,0,1]).card=7):False:=by
  classical
  let S:=T.rotate.rotate
  let I₀:=plane730 S ![1,0,1]
  let O:=I₀\A1set
  have hI₀:∀i∈I₀,wRow S ![1,0,1] i=0:=by
    intro i hi;exact (mem_plane730 _ _ _).mp hi
  have hn:∀i∈Finset.univ\I₀,wRow S ![1,0,1] i≠0:=by
    intro i hi he
    exact (Finset.mem_sdiff.mp hi).2 ((mem_plane730 _ _ _).mpr he)
  have h5in:pv5set730⊆I₀:=chartOne_PV_in C
  have hL:A1set⊆I₀:=(show A1set⊆pv5set730 by decide).trans h5in
  have h9:9∈I₀:=h5in (by decide)
  have h10:10∈I₀:=h5in (by decide)
  have h11:11∉I₀:=by
    intro hi
    have hh:=hI₀ 11 hi
    rw [wRow_outer _ _ _ _ _ C.V11] at hh
    exact vec0_ne730 (by simpa [dotProduct,Fin.sum_univ_three,vec2] using hh)
  have h12:12∉I₀:=by
    intro hi
    have hh:=hI₀ 12 hi
    rw [wRow_outer _ _ _ _ _ C.V12] at hh
    have he:(C.z-1)•(vec0:Fin 3→K)=0:=by simpa [dotProduct,Fin.sum_univ_three,sub_eq_add_neg,add_comm] using hh
    exact smul_ne_zero (sub_ne_zero.mpr C.hz) vec0_ne730 he
  have h3out:3∉I₀:=by
    intro hi
    exact old_station_crosses730 S vec1 ![1,0,1] 3 (by rw [C.stations.B1];decide) hi
  have hOnly:∀H⊆I₀,CAtom S.rotate.rotate H→H=A1set:=by
    intro H hsub hH
    rcases C.stations.allA H hH with rfl|rfl
    · have h0:=hI₀ 0 (hsub (by decide))
      rw [wRow_outer _ _ _ _ _ C.V0] at h0
      exact False.elim (vec0_ne730 (K:=K) (by simpa [dotProduct,Fin.sum_univ_three,vec0] using h0))
    · rfl
  obtain ⟨E⟩:=exact_plane7_mixed730 h.rotate.rotate (by simp) vec1 ![1,0,1] vec1 ![1,1,0]
    vec1_ne730 v101_ne730 vec1_ne730 v110_ne730 (by rw [C.stations.B1];decide) I₀ A1set h7 hI₀ hn
    C.stations.A1 (by decide) hL (by simp [dotProduct,Fin.sum_univ_three,vec1]) hOnly
  by_cases h7in:7∈I₀
  · exact chartOne_PV_overlap730 h C I₀ h7 hL h7in h9 h11 h12 h3out E
  have hsup:activeSlice T.rotate (Matrix.vecMulVec E.t E.b)=insert E.l (I₀\A1set):=E.hsupport
  have hkill (i:Fin 21) (hi:i∉I₀):T.alpha (Matrix.vecMulVec E.t E.b) i=0:=by
    by_contra hn
    have hh:i∈activeSlice T.rotate (Matrix.vecMulVec E.t E.b):=by simpa [activeSlice,MatrixTape.alpha] using hn
    rw [hsup] at hh
    rcases Finset.mem_insert.mp hh with he|hm
    · exact hi (he.symm▸hL E.hl)
    · exact hi (Finset.mem_sdiff.mp hm).1
  have ht02:E.t 0+E.t 2=0:=by simpa [dotProduct,Fin.sum_univ_three] using E.htplane
  have hb2:E.b 2=0:=chartOne_PV_C2_normal C E.t E.b E.ht ht02 (hkill 11 h11) (hkill 12 h12)
  let R:=T.reverse.rotate
  have hspan:activeU R.rotate.rotate O=pointBank E.b⊔K∙R.W E.l:=by
    simpa [O,R,MatrixTape.reverse,MatrixTape.rotate] using E.hUspan
  have hLzero:∀i∈A1set,wRow R vec2 i=0:=by
    intro i hi
    simp [A1set] at hi
    rcases hi with rfl|rfl|rfl
    · have hh:R.W 2=Matrix.vecMulVec ![1,1,0] vec0:=by change (T.W 2).transpose=_;rw [C.W2,Matrix.transpose_vecMulVec]
      rw [wRow_outer _ _ _ _ _ hh];simp [dotProduct,Fin.sum_univ_three,vec2]
    · have hh:R.W 4=Matrix.vecMulVec ![1,1,0] ![C.d-1,1,-C.d]:=by change (T.W 4).transpose=_;rw [C.W4,Matrix.transpose_vecMulVec]
      rw [wRow_outer _ _ _ _ _ hh];simp [dotProduct,Fin.sum_univ_three,vec2]
    · have hh:R.W 6=Matrix.vecMulVec ![1,1,0] ![-1,0,1]:=by change (T.W 6).transpose=_;rw [C.W6,Matrix.transpose_vecMulVec]
      rw [wRow_outer _ _ _ _ _ hh];simp [dotProduct,Fin.sum_univ_three,vec2]
  have hdot:dotProduct vec2 E.b=0:=by simpa [dotProduct,Fin.sum_univ_three,vec2] using hb2
  have hsub:I₀⊆plane730 R vec2:=by
    intro i hi
    rw [mem_plane730]
    by_cases hj:i∈A1set
    · exact hLzero i hj
    · apply wRow_join_zero730 vec2 E.b E.l i hdot (hLzero _ E.hl)
      rw [←hspan]
      exact activeU_mem R.rotate.rotate O i (Finset.mem_sdiff.mpr ⟨hi,hj⟩)
  have hh:7∈plane730 R vec2:=by
    have he:R.W 7=Matrix.vecMulVec ![0,-1,0] vec0:=by change (T.W 7).transpose=_;rw [C.W7,Matrix.transpose_vecMulVec]
    rw [mem_plane730,wRow_outer _ _ _ _ _ he]
    simp [dotProduct,Fin.sum_univ_three,vec2]
  have hsub':insert 7 I₀⊆plane730 R vec2:=by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hm
    · exact hh
    · exact hsub hm
  have hcap:=chartOne_C2_row_plane_cap730 h C
  have hc:=Finset.card_le_card hsub'
  rw [Finset.card_insert_of_notMem h7in,h7] at hc
  change (plane730 R vec2).card≤7 at hcap
  omega

#print axioms chartOne_C2_row_plane_cap730
#print axioms chartOne_PV_exact7_730
end M3Low223
