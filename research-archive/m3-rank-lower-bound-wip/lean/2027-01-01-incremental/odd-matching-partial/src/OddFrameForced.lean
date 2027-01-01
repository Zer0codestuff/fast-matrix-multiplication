import OddCompanionStationTerminal
import OddPlaneEightCount
import OddNormal

/-! Old-axis plane8: all non-frame cases are eliminated using the
stationary partition, literal pair exchange and the independently
verified two-full-exterior companion simplification. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem oddBasisNZ (j:Fin 3):(basisE j:V)≠0:=by
  intro h
  have he:=congrFun h j
  simpa [basisE] using he

theorem oddBasisDistinct (j k:Fin 3) (h:j≠k):(basisE j:V)∉K∙basisE k:=by
  intro hm
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
  have he:=congrFun hc j
  simpa [basisE,h] using he

namespace NormalOdd666
variable (R:NormalOdd666 K)

theorem A3 (j:Fin 2):(activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))).card=3:=by
  rw [R.Aeq];exact oddSetsA_card j

theorem B3 (j:Fin 2):(activeSlice R.T.rotate.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))).card=3:=by
  rw [R.Beq];exact oddSetsB_card j

theorem C3 (j:Fin 2):(activeSlice R.T (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))).card=3:=by
  rw [R.Ceq];exact oddSetsC_card j

theorem AcoverPair (G:Finset (Fin 21)) (h:CAtom R.T.rotate G):
    G=activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis 0)) (basisE (oppositeAxis 0)))∨
    G=activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis 1)) (basisE (oppositeAxis 1))) :=by
  obtain ⟨j,hj⟩:=R.coverA G h
  rw [R.Aeq,R.Aeq]
  fin_cases j
  · exact Or.inl hj.symm
  · exact Or.inr hj.symm

theorem AmeetOldB (I₀:Finset (Fin 21)) (hB:∀j,oddSetsB j⊆I₀) (j:Fin 2):
    (oddSetsA j∩I₀).Nonempty:=by
  fin_cases j
  · exact ⟨0,Finset.mem_inter.mpr ⟨by decide,hB 1 (by decide)⟩⟩
  · exact ⟨2,Finset.mem_inter.mpr ⟨by decide,hB 0 (by decide)⟩⟩

theorem CmeetOldB (I₀:Finset (Fin 21)) (hB:∀j,oddSetsB j⊆I₀) (j:Fin 2):
    (oddSetsC j∩I₀).Nonempty:=by
  fin_cases j
  · exact ⟨5,Finset.mem_inter.mpr ⟨by decide,hB 1 (by decide)⟩⟩
  · exact ⟨4,Finset.mem_inter.mpr ⟨by decide,hB 0 (by decide)⟩⟩

theorem oldC_row_excluded (r:V) (I₀:Finset (Fin 21))
    (hB:∀j,oddSetsB j⊆I₀) (hplane:∀i∈I₀,wRow R.T r i=0)
    (a:V) (ha:a≠0) (hr:r≠0) (h3:(activeSlice R.T (Matrix.vecMulVec a r)).card=3):False:=by
  have hC:CAtom R.T (activeSlice R.T (Matrix.vecMulVec a r)):=⟨h3,a,r,ha,hr,rfl⟩
  obtain ⟨j,hj⟩:=R.coverC _ hC
  obtain ⟨i,hi⟩:=CmeetOldB I₀ hB j
  have hmem:i∈activeSlice R.T (Matrix.vecMulVec a r):=hj ▸ (Finset.mem_inter.mp hi).1
  have hγ:R.T.gamma (Matrix.vecMulVec a r) i≠0:=by simpa [activeSlice] using hmem
  exact hγ (by rw [gamma_outer_wRow,hplane i (Finset.mem_inter.mp hi).2,zero_dotProduct])

end NormalOdd666

theorem two_tag_extract666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    (D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)) (h:T.BrentExact) (hr:r≠0)
    (hplane:∀i∈I₀,wRow T r i=0)
    (hz:D.Z.card=3) (hcard:D.tags.card=2):
    ∃a:V,a≠0∧(activeSlice T (Matrix.vecMulVec a r)).card=3:=by
  classical
  let J:=Finset.univ\I₀
  obtain ⟨l1,l2,hne,he⟩:=Finset.card_eq_two.mp hcard
  have h1:l1∈D.tags:=by rw [he];simp
  have h2:l2∈D.tags:=by rw [he];simp
  obtain ⟨w1,hw1,hW1⟩:=D.groupLine l1 h1
  obtain ⟨w2,hw2,hW2⟩:=D.groupLine l2 h2
  obtain ⟨a,ha,ha1,ha2⟩:=two_rows_common_nonzero730 w1 w2
  have hs:activeSlice T (Matrix.vecMulVec a r)⊆D.Z:=by
    intro i hi
    by_contra hnot
    have hγ:T.gamma (Matrix.vecMulVec a r) i≠0:=by simpa [activeSlice] using hi
    apply hγ
    by_cases hj:i∈J
    · let k:{i // i∈J}:=⟨i,hj⟩
      have hn:D.τ k≠D.fresh:=fun he=>hnot (D.Ztag ▸ (groupLabels_mem_iff J D.τ D.fresh k).mpr he)
      have htag:D.τ k∈D.tags:=Finset.mem_erase.mpr ⟨hn,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩
      rw [he] at htag
      rcases Finset.mem_insert.mp htag with hh|hh
      · have hm:=hW1 i ((groupLabels_mem_iff J D.τ l1 k).mpr hh)
        obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
        rw [gamma_outer_wRow,←hc,smul_dotProduct,ha1,smul_zero]
      · have hm:=hW2 i ((groupLabels_mem_iff J D.τ l2 k).mpr (Finset.mem_singleton.mp hh))
        obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
        rw [gamma_outer_wRow,←hc,smul_dotProduct,ha2,smul_zero]
    · have hzero:wRow T r i=0:=hplane i (by simpa [J] using hj)
      rw [gamma_outer_wRow,hzero,zero_dotProduct]
  have hcap:=Finset.card_le_card hs
  have hlo:=rankOne_support_mass h a r ha hr
  rw [hz] at hcap
  rw [Fintype.card_fin] at hlo
  exact ⟨a,ha,le_antisymm hcap hlo⟩

set_option maxHeartbeats 800000 in
theorem old_axis_plane8_frame_forced666 (R:NormalOdd666 K) (r:V) (hr:r≠0)
    (I₀:Finset (Fin 21)) (h8:I₀.card=8) (hB:∀j,oddSetsB j⊆I₀)
    (hplane:∀i∈I₀,wRow R.T r i=0)
    (D:StationaryEightData R.T r (Finset.univ\I₀)):
    D.Z.card=1∧D.tags.card=4∧∀l∈D.tags,D.n l=1∧(D.group l).card=3:=by
  classical
  let J:=Finset.univ\I₀
  have hn:=saturated_plane_nonzero_exterior666 R.exact r hr I₀ h8 hplane
  rcases odd_plane8_count666 D.tags D.n (fun l=>(D.group l).card) D.Z.card D.Zcard
    D.groupRankPositive D.groupCardCap D.groupRankOneCap D.sumRank D.sumCard with h1|h2|h3|h4
  · exact h1
  · obtain ⟨l,hl,hn1,hm2⟩:=h2.2
    exact False.elim (D.plane8_pair_impossible666 R.exact hr h8 hplane hn l hl hn1 hm2)
  · obtain ⟨l,hl,hn2,hm5⟩:=h3.2
    obtain ⟨w,hw,hLine,H,hH,hd,hpl⟩:=D.plane8_full_group_companion666 R.exact hr h8 hplane l hl hn2 hm5
    exact False.elim (odd_companion_station_impossible666 R.exact I₀ H w hw hH hd hpl
      (fun j=>basisE (oldAxis j)) (fun j=>basisE (oppositeAxis j))
      (fun j=>basisE (oldAxis j)) (fun j=>basisE (oppositeAxis j))
      (fun j=>oddBasisNZ _) (fun j=>oddBasisNZ _) (fun j=>oddBasisNZ _) (fun j=>oddBasisNZ _)
      R.A3 R.B3 (by rw [R.Aeq,R.Aeq];decide) (oddBasisDistinct _ _ (by decide))
      (fun j=>by rw [R.Beq];exact hB j) (fun j=>by rw [R.Aeq];exact NormalOdd666.AmeetOldB I₀ hB j)
      R.AcoverPair)
  · obtain ⟨a,ha,ha3⟩:=two_tag_extract666 D R.exact hr hplane h4.1 h4.2.1
    exact False.elim (R.oldC_row_excluded r I₀ hB hplane a ha hr ha3)

#print axioms NormalOdd666.oldC_row_excluded
#print axioms two_tag_extract666
#print axioms old_axis_plane8_frame_forced666
end M3Odd222
